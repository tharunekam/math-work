import { B, C, DL, HH, HL, L, M, ONE, PP, WL, Z0, Z1, differences, empty, minus, one, plus, rows, scale, sq, times, zero } from './sharp-stars-generic-rank.mjs';
import { SCALE, ceil, contradictory, exactDiv, floor, iAdd, iDiv, iEval, iMul, iPoly, iSub, ic, primitive, squareRoot, strip, zgcd } from './sharp-stars-low-order.mjs';

// All outward-rounded intervals have denominator 2^72. Work in the coordinates
// (X,√3 Y), scaled by L, so each squared distance uses the same positive factor.
function switchRanges(kI,sI,T){
 const cv=p=>iEval(p,kI),ext=([u,v])=>iAdd(cv(u),iMul(sI,cv(v)));
 const l=cv(L),r=ext(DL),z0=cv(Z0),z1=cv(Z1), xx=ext(HL),ww=ext(WL),hh=ext(HH);
 const sqI=a=>a[0]<0n&&a[1]>0n?[0n,iMul(a,a)[1]]:iMul(a,a);
 const two=ic(2),three=ic(3),four=ic(4),half=[SCALE/2n,SCALE/2n];
 const planeDist=(p,q)=>iAdd(sqI(iSub(p[0],q[0])),iMul(three,sqI(iSub(p[1],q[1]))));
 const mirror=p=>[iSub(l,p[0]),p[1]];
 const t2=iMul(three,sqI(T)),den=iAdd(ic(1),t2),mx=iMul(t2,sqI(z0)),mz=sqI(z1),den2=iAdd(mx,mz);
 if(den[0]<=0n||den2[0]<=0n)return [];
 const b=[iDiv(iMul(r,iSub(ic(1),t2)),den),iDiv(iMul(two,iMul(r,T)),den)];
 const bm=[iDiv(iMul(r,iSub(mx,mz)),den2),iDiv(iMul(two,iMul(r,iMul(z1,iMul(z0,T)))),den2)];
 const v=[iAdd(xx,ww),hh],u=mirror(v),y=[xx,iSub(hh,sI)];
 function lowSwitch(b){
  const chord=planeDist(b,v),num=iSub(iMul(four,sqI(l)),chord),den=iSub(iMul(four,sqI(r)),chord);
  if(num[0]<=0n||den[0]<=0n)return null;const ratio=iDiv(num,den);
  if(ratio[0]<0n)return null;const rt=[squareRoot(ratio[0]*SCALE),squareRoot(ratio[1]*SCALE)+1n];
  const f=iMul(half,iSub(ic(1),rt));return [iMul(f,iAdd(v[0],b[0])),iMul(f,iAdd(v[1],b[1]))];
 }
 const z=lowSwitch(b),zm=lowSwitch(bm);if(!z||!zm)return [];
 const pts=[[ic(0),ic(0)],[l,ic(0)],[xx,xx],u,v,b,mirror(bm),y,z,mirror(zm)],out=[];
 for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++)out.push(planeDist(pts[i],pts[j]));return out;
}
function quick(kI){
 const rad=iEval(PP,kI);
 if(rad[0]<=0n)return false;
 const sI=[squareRoot(rad[0]*SCALE),squareRoot(rad[1]*SCALE)+1n];
 const ext=([a,b])=>iAdd(iEval(a,kI),iMul(sI,iEval(b,kI)));
 const vals=rows.map(r=>({n:r.n.map(ext),d:r.d.map(ext)}));
 const lower=iDiv(iEval(Z1,kI),iMul(ic(3),iMul(iEval(Z0,kI),kI)));
 const stack=[[0,0n,ceil(SCALE,3n)]];
 while(stack.length){
  const [depth,lo,hi]=stack.pop(),T=[lo,hi];if(hi<lower[0]||lo>kI[1])continue;
  const original=[];
  for(const q of vals){
   const den=iPoly(q.d,T);if(den[0]<=0n)return false;
   original.push(iDiv(iPoly(q.n,T),den));
  }
  const all=original.concat(switchRanges(kI,sI,T)).sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);
  let last=0n,count=0;for(const [low,high] of all)if(low>last){count++;last=high}
  if(count>=14)continue;if(depth>=12)return false;
  const mid=(lo+hi)/2n;stack.push([depth+1,lo,mid],[depth+1,mid,hi]);
 }
 return true;
}
function firstPass(){
 const low=floor(23n*SCALE,100n),high=ceil(SCALE,3n),work=[[low,high,0]];
 let good=0;const bad=[],depths={};
 while(work.length){
  const [a,b,n]=work.pop();let ok;
  try{ok=quick([a,b]);}catch(e){if(!String(e).includes('nonpositive denominator'))throw e;ok=false;}
  if(ok){good++;depths[n]=(depths[n]||0)+1;continue}
  if(n===11){bad.push([a,b]);continue}
  const mid=(a+b)/2n;work.push([mid,b,n+1],[a,mid,n+1]);
 }
 const merged=[];for(const v of bad){if(merged.length&&merged.at(-1)[1]===v[0])merged.at(-1)[1]=v[1];else merged.push(v.slice())}
 return {good,uncovered:bad.length,depths,merged};
}

// Quadratic-field determinant and rational norms of individual comparisons.
function qExactDiv(a,b){if(empty(a))return zero;if(!b[1].length)return [exactDiv(a[0],b[0]),exactDiv(a[1],b[0])];const bc=[b[0],scale(b[1],-1)],den=M(b,bc)[0],num=M(a,bc);return [exactDiv(num[0],den),exactDiv(num[1],den)]}
function qResult(f,g){const n=f.length-1,m=g.length-1;if(!n&&!m)return ONE;
 if(!n||!m){let r=ONE;for(let i=0;i<(n||m);i++)r=M(r,(n?g:f)[0]);return r}
 const size=m+n,rr=[];for(const [p,t] of [[f,m],[g,n]])for(let i=0;i<t;i++){const row=Array(size).fill(zero);for(let j=0;j<p.length;j++)row[i+j]=p[j];rr.push(row)}
 let last=ONE,sign=1;for(let k=0;k<size-1;k++){let j=k;while(j<size&&empty(rr[j][k]))j++;if(j===size)return zero;
 if(j!==k){[rr[k],rr[j]]=[rr[j],rr[k]];sign=-sign}
 for(let i=k+1;i<size;i++)for(let j=k+1;j<size;j++)rr[i][j]=qExactDiv(B(M(rr[k][k],rr[i][j]),M(rr[k][j],rr[i][k])),last);
 last=rr[k][k];}return C(rr[size-1][size-1],sign);
}
const qNorm=a=>minus(sq(a[0]),times(PP,sq(a[1])));
// If a coefficient-polynomial content vanishes, the corresponding equality need not
// constrain the low angle. Keep that content as a separate candidate before dividing.
const short=rows.map((r,i)=>i).filter(i=>i>=2);
const qs=differences.filter(o=>short.includes(o.i)&&short.includes(o.j)).map(e=>{
 const flat=e.p.flatMap(c=>c),co=flat.reduce(zgcd,[]);const f=e.p.map(c=>c.map(v=>exactDiv(v,co)));return {...e,co,f};
});function conjugateNorm(i,j){
 const e=differences.find(q=>(q.i===i&&q.j===j)||(q.i===j&&q.j===i));if(!e)throw Error('unlisted row pair');
 const A=e.p.map(x=>x[0]),B=e.p.map(x=>x[1]);
 function product(a,b){const q=Array.from({length:a.length+b.length},()=>[]);for(let h=0;h<a.length;h++)for(let l=0;l<b.length;l++)q[h+l]=plus(q[h+l],times(a[h],b[l]));return q;}
 const aa=product(A,A),bb=product(B,B);
 const out=Array.from({length:Math.max(aa.length,bb.length)},(_,c)=>minus(aa[c]||[],times(PP,bb[c]||[])));while(out.length&&!out.at(-1).length)out.pop();return out;
}
const qnr=qs.map(e=>{let n=conjugateNorm(e.i,e.j),content=n.reduce(zgcd,[]);n=n.map(a=>exactDiv(a,content));return {n,content}});function translate(p,A,B,d){
 let value=[],power=1n;
 for(let i=d;i>=0;i--){value=plus(times(value,[A,1n]),scale([p[i]||0n],power));power*=B;}
 return value;
}
function tensorShift(f,A,B){const deg=Math.max(...f.map(p=>p.length-1));return f.map(p=>translate(p,A,B,deg));}
const localShift=[[6n,25n],[1n,3n]].map(([a,b])=>qnr.map(q=>tensorShift(q.n,a,b)));
function mobius(p,a,b,d){
 const n=p.length-1;let q=[p[n]],power=one;
 for(let i=n-1;i>=0;i--){
   power=times(power,[d,d]);q=plus(times(q,[a,b]),scale(power,p[i]));
 }
 return q;
}
function noRootBySigns(p,a,b,d){
 const stack=[[a,b,d,0]];let leaves=0,depth=0;
 while(stack.length){
  const [lo,hi,den,k]=stack.pop(),co=mobius(p,lo,hi,den);
  if(!co[0]||!co.at(-1))throw Error('endpoint root');
  if(co.every(x=>x>=0n)||co.every(x=>x<=0n)){leaves++;depth=Math.max(depth,k);continue}
  if(k>=18)throw Error('unresolved sign interval');
  stack.push([2n*lo,lo+hi,2n*den,k+1],[lo+hi,2n*hi,2n*den,k+1]);
 }
 return {leaves,depth};
}
const signBands=[[2391n,2394n,10000n],[3304n,3334n,10000n]];
const masksSeen=new Map();let goodCells=0,shortCells=0,hardCells=0;
function explore(kI,depthT){
 const rad=iEval(PP,kI),sI=[squareRoot(rad[0]*SCALE),squareRoot(rad[1]*SCALE)+1n], ext=([a,b])=>iAdd(iEval(a,kI),iMul(sI,iEval(b,kI)));
 const vals=rows.map(r=>({n:r.n.map(ext),d:r.d.map(ext)})), fp=qs.map(o=>o.f.map(ext));
 const low=kI[1]*3n<SCALE*9n/10n, aa=low?6n:1n, bb=low?25n:3n,local=iSub(iMul(ic(bb),kI),ic(aa));
 const fn=localShift[low?0:1].map(o=>o.map(v=>iEval(v,local)));
 const zmin=iDiv(iEval(Z1,kI),iMul(ic(3),iMul(iEval(Z0,kI),kI)));
 const work=[[0,0n,ceil(SCALE,3n)]];let maxM=0;
 while(work.length){
 const [n,lo,hi]=work.pop();if(hi<zmin[0]||lo>kI[1])continue;const T=[lo,hi];
 const rv=vals.map(q=>{const dn=iPoly(q.d,T);return dn[0]>0n?iDiv(iPoly(q.n,T),dn):[0n,1000000n*SCALE]}),all=rv.concat(switchRanges(kI,sI,T));all.sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);
 let cnt=0,last=null;for(const [low,high]of all)if(low>0n&&(last===null||low>last)){cnt++;last=high}
 if(cnt>=14){goodCells++;continue}
 const e=[];for(let j=0;j<qs.length;j++){const {i:id,j:jd}=qs[j];if(rv[id][1]<rv[jd][0]||rv[jd][1]<rv[id][0])continue;
 const x=iPoly(fp[j],T);if(x[0]<=0n&&x[1]>=0n){const n=iPoly(fn[j],T);if(n[0]<=0n&&n[1]>=0n)e.push(j);}}
 const p=rows.map((_,i)=>i),root=i=>p[i]===i?i:root(p[i]);for(const t of e){const o=qs[t];p[root(o.i)]=root(o.j)}
 if(new Set(p.map((_,i)=>root(i))).size>=14){shortCells++;continue}
 if(n<depthT){const m=(lo+hi)/2n;work.push([n+1,lo,m],[n+1,m,hi]);continue}
 const a=e.join(',');if(!masksSeen.has(a))masksSeen.set(a,{e,boxes:[]});masksSeen.get(a).boxes.push([kI[0],kI[1],lo,hi].map(String));hardCells++;maxM=Math.max(maxM,e.length);
 }
 return maxM;
}
const forcedOrder=[['xu','uv'],['bv','bx'],['bx','bu'],['mv','mx'],['mx','mu'],['xu','bx'],['xu','mx'],['uv','bu'],['uv','mu'],['uv','bc'],['uv','mc'],['mc','bc'],['bx','mx'],['bu','mu'],['bv','mv'],['ay','xy']];
const possibleSingle=qs.map(q=>!contradictory([[rows[q.i].name,rows[q.j].name]],forcedOrder));
function forest(inds){
 const p=rows.map((_,i)=>i),root=(i)=>i===p[i]?i:root(p[i]);let strict=forcedOrder.map(([a,b])=>[rows.findIndex(q=>q.name===a),rows.findIndex(q=>q.name===b)]);
 for(const i of inds){const {i:x,j:y}=qs[i];const u=root(x),v=root(y);if(u===v)return false;p[u]=v;}
 const vertices=new Set(p.map((_,i)=>root(i))),m=Array(16).fill(0);for(const [u,v] of strict)m[root(u)]|=1<<root(v);
 for(const a of vertices)for(const b of vertices)if(m[b]&(1<<a))m[b]|=m[a];
 for(const v of vertices)if(m[v]&(1<<v))return false;return true;
}
const modP=1009,Mv=a=>((a%modP)+modP)%modP,evOne=a=>{let s=0n;for(let i=a.length-1;i>=0;i--)s=(s*2n+a[i])%1009n;return Mv(Number(s))};
const field=qs.map(o=>o.f.map(([a,b])=>Mv(evOne(a)+113*evOne(b))));
function inverse(x){let y=1,k=1007;while(k){if(k&1)y=Mv(y*x);x=Mv(x*x);k>>=1}return y}
function mtrim(p){while(p.length&&!p.at(-1))p.pop();return p}
function mgcd(f,g){f=mtrim(f.slice());g=mtrim(g.slice());while(g.length){let p=f.slice();const il=inverse(g.at(-1));while(p.length>=g.length){const n=p.length-g.length,v=Mv(p.at(-1)*il);for(let i=0;i<g.length;i++)p[n+i]=Mv(p[n+i]-v*g[i]);mtrim(p)}f=g;g=p}return f}
const initial=firstPass(),windows=initial.merged;
if(windows.length!==2)throw Error('unexpected uncovered interval layout');
for(const [i,w] of windows.entries()){
 const [a,b,d]=signBands[i];if(a*SCALE>w[0]*d||w[1]*d>b*SCALE)throw Error('uncovered interval outside sign certificate');
}
const signCheck=(p)=>{const v=strip(p);if(!v.length)throw Error('identically zero parameter condition');return signBands.map(w=>noRootBySigns(v,...w));};
for(let i=0;i<qs.length;i++){
 signCheck(qs[i].co);signCheck(qnr[i].content);
 if(qs[i].f.length===1)signCheck(qNorm(qs[i].f[0]));
}
for(const w of windows){
 const [l,h]=w,n=Number(((h-l)*2048n+SCALE/20n)/(SCALE*31n/300n));
 if(!n)throw Error('empty interval partition');
 for(let i=0;i<n;i++)explore([l+(h-l)*BigInt(i)/BigInt(n),l+(h-l)*BigInt(i+1)/BigInt(n)],11);
}
function chooseEliminants(graphs){

const comp=new Map(),trip=new Set();for(const g of graphs){const ee=g.e.filter(i=>possibleSingle[i]&&qs[i].f.length>1);for(let x=0;x<ee.length;x++)for(let y=0;y<x;y++)for(let z=0;z<y;z++){const iv=[ee[z],ee[y],ee[x]];if(forest(iv))trip.add(iv.join(','));}}
const costs={};for(const s of trip){const a=s.split(',').map(Number);for(let x=0;x<3;x++)for(let y=0;y<x;y++){const i=a[y],j=a[x],key=i+','+j;if(costs[key]!==undefined)continue;const F=qs[i].f,G=qs[j].f;const sz=Math.max(...F.concat(G).map(q=>q[0].length+(q[1].length?1:0)));const d=(F.length-1)*(G.length-1);costs[key]=mgcd(field[i],field[j]).length>1?1e9:d*(1+sz/15)*(F.some(c=>c[1].length)&&G.some(c=>c[1].length)?2:1);}}
let select={},tripleCorr=[];const hits=new Map();
for(const s of trip){const a=s.split(',').map(Number),opts=[];for(let x=0;x<3;x++)for(let y=0;y<x;y++){const key=a[y]+','+a[x];if(costs[key]<1e8)opts.push(key);}if(!opts.length){tripleCorr.push(a);continue;}hits.set(s,opts);for(const id of opts)select[id]=(select[id]||0)+1;}
let picks=[];while(hits.size){let best=null,score=-1;for(const [id,count] of Object.entries(select)){const z=count/(1+costs[id]/60);if(z>score){best=id;score=z}}picks.push(best.split(',').map(Number));for(const [s,opts] of hits)if(opts.includes(best)){hits.delete(s);for(const j of opts)select[j]--}delete select[best];}
return {singles:possibleSingle.filter(Boolean).length,triples:trip.size,picks,uncovered:tripleCorr};

}
const cover=chooseEliminants([...masksSeen.values()]);
if(cover.uncovered.length)throw Error('uncovered equality forest');
const checks=cover.picks.map(([i,j])=>{
 const polynomial=primitive(qNorm(qResult(qs[i].f,qs[j].f)));
 if(!polynomial.length)throw Error('zero resultant');
 const small=strip(polynomial),signs=signCheck(polynomial);
 return [i,j,polynomial.length-1,small.length-1,signs.map(v=>v.leaves),signs.map(v=>v.depth)];
});
const summary={intervalScale:String(SCALE),firstPass:{...initial,merged:windows.map(w=>w.map(String))},
 secondPass:{separatedCells:goodCells,atMostTwoCoincidences:shortCells,residualCells:hardCells,graphs:masksSeen.size},
 eligibleEqualities:cover.singles,requiredForests:cover.triples,pairResultants:checks.length,
 maximumNormDegree:Math.max(...checks.map(x=>x[2])),maximumSignDepth:Math.max(...checks.flatMap(x=>x[5])),checks};
console.log(JSON.stringify(summary));
