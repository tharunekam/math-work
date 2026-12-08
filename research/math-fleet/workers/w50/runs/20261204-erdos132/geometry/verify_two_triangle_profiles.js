function twoTriangleProfiles(poly,kind){
 const {add,sub,mul,gcd,quo,prim}=poly,K0=x=>x===0?[]:[BigInt(x)],sc=(a,k)=>mul(a,K0(k)),D=[1n,0n,3n],k=a=>a.join(','),norm=(x,y)=>add(add(mul(x,x),mul(x,y)),mul(y,y));
 const rot=([x,y])=>[sc(add(x,y),-1),x],start=[D,[]],second=[[1n,-2n,-3n],[0n,4n]],P=[start,rot(start),rot(rot(start)),second,rot(second),rot(rot(second))];
 const lengths=[sc(D,3),...P.slice(3).map(([x,y])=>sub(sc(D,2),add(sc(x,2),y)))],zero=[],all=[0,1,2,3,4,5];
 const squarefree=f=>f.length<=1?prim(f):quo(prim(f),gcd(f,f.slice(1).map((x,i)=>x*BigInt(i+1))));
 const uniq=a=>[...new Map(a.filter(f=>f.length>1).map(f=>[k(f),f])).values()];
 function need(L,fs){if(fs.some(f=>!f.length))return L;const A=uniq(fs.map(squarefree));return L===null?A:uniq(L.flatMap(f=>A.map(g=>gcd(f,g))));}
 function avoid(L,f){if(!f.length)return [];if(L===null)return null;return uniq(L.map(g=>quo(g,gcd(g,f))));}
 const bad=[D,...lengths];for(let i=0;i<4;i++)for(let j=0;j<i;j++)bad.push(sub(lengths[i],lengths[j]));
 const rows=[];
 for(let mask=0;mask<64;mask++){const J=all.filter(i=>mask&(1<<i)),anchors=all.filter(i=>!(mask&(1<<i)));if(anchors.length<3||kind==='one'&&J.length>2)continue;
 const [a,b,c]=anchors,normal=i=>{const x=sub(P[i][0],P[a][0]),y=sub(P[i][1],P[a][1]);return [add(sc(x,2),y),add(x,sc(y,2))];},[e,f]=normal(b),[g,h]=normal(c),det=sub(mul(e,h),mul(f,g)),H=mul(D,mul(det,det));if(!det.length)throw Error('collinear pins');
 for(let l=0;l<4;l++)for(let m=0;m<4;m++)for(let n=0;n<4;n++){if(l===m&&m===n)continue;
 const u=sub(lengths[l],lengths[m]),v=sub(lengths[l],lengths[n]),X=sub(mul(u,h),mul(v,f)),Y=sub(mul(v,e),mul(u,g)),XD=mul(X,D),YD=mul(Y,D);
 const spoke=i=>norm(sub(XD,mul(P[i][0],det)),sub(YD,mul(P[i][1],det))),old=lengths.map(s=>mul(s,H));
 let L=need(null,[sub(spoke(a),old[l])]);if(L&&!L.length)continue;
 const sp=all.map(spoke);for(const i of anchors.slice(3)){L=need(L,old.map(o=>sub(sp[i],o)));if(L&&!L.length)break;}
 if(L&&!L.length)continue;
 if(J.length===2&&kind==='one')L=need(L,[sub(sp[J[0]],sp[J[1]])]);
 if(L&&!L.length)continue;
 const exc=[...bad,det,sub(norm(X,Y),mul(det,det))];for(const i of J)for(const o of old)exc.push(sub(sp[i],o));
 for(const z of exc){L=avoid(L,z);if(L&&!L.length)break;}
 if(L===null||L.length)rows.push({mask,l,m,n,L,exc,X,Y,det});}}
 const factors=[];for(const r of rows)for(let f of(r.L||[])){for(let i=0;i<factors.length&&f.length>1;i++){const g=factors[i],d=gcd(f,g);if(d.length<2)continue;f=quo(f,d);if(k(d)!==k(g)){factors[i]=d;factors.push(quo(g,d));}}if(f.length>1)factors.push(f);}
 for(const r of rows)if(r.L===null)for(const e of r.exc){for(let i=0;i<factors.length;i++){const g=factors[i],d=gcd(g,e);if(d.length>1&&k(d)!==k(g)){factors[i]=d;factors.push(quo(g,d));}}}
 const generics=rows.filter(r=>r.L===null).length,atoms=factors.map(f=>({f:k(f),count:rows.filter(r=>r.L===null?!r.exc.some(e=>gcd(f,e).length>1):r.L.some(g=>gcd(f,g).length===f.length)).length}));
 const population=[];
 function visit(t){
  const sites=rows.filter(r=>r.L===null?!r.exc.some(e=>gcd(t,e).length>1):r.L.some(g=>gcd(t,g).length===t.length));
  const V=[...P.map(([X,Y])=>({X,Y,det:D})),{X:[],Y:[],det:[1n]},...sites],labels=[],M=V.map(()=>[]);
  for(let i=0;i<V.length;i++)for(let j=0;j<i;j++){
   const a=V[i],b=V[j],dx=sub(mul(a.X,b.det),mul(b.X,a.det)),dy=sub(mul(a.Y,b.det),mul(b.Y,a.det)),N=norm(dx,dy),dd=mul(a.det,b.det),den=mul(dd,dd);
   const z=gcd(t,N);if(z.length>1){if(z.length<t.length){visit(z);visit(quo(t,z));return;}throw Error('zero candidate distance');}
   let id=labels.length;for(let l=0;l<labels.length;l++){const u=labels[l],d=gcd(t,sub(mul(u.n,den),mul(N,u.d)));if(d.length>1){if(d.length<t.length){visit(d);visit(quo(t,d));return;}id=l;break;}}
   if(id===labels.length)labels.push({n:N,d:den});M[i][j]=id;
  }
  const base=[0,1,2,3,4,5],K=new Set(base.flatMap((i)=>M[i].slice(0,i))),outside=V.map((_,i)=>i).slice(6);
  let best=6,visits=0,rare=Infinity;function search(picked,from,col){visits++;const n=picked.length;best=Math.max(best,n);if(n>=17){const count=new Map();for(const a of picked)for(const b of picked)if(b<a){const e=M[a][b];count.set(e,(count.get(e)||0)+1);}rare=Math.min(rare,[...count.values()].filter(z=>z<=n).length);}
   for(let j=from;j<outside.length;j++){const i=outside[j],fresh=new Set([...col,...picked.map(c=>M[i][c])]);if(fresh.size<=8)search([...picked,i],j+1,fresh);}}
  search(base,0,K);population.push({f:k(t),candidates:V.length,max:best,visits,minRare:rare===Infinity?null:rare});
 }
 for(const f of factors)visit(f);
 return {kind,generics,records:rows.length,atoms,maximum:Math.max(generics,...atoms.map(r=>r.count)),population,genericUpper:7+generics,exceptionalUpper:Math.max(...population.map(z=>z.max))};
}

const {integerPolynomials}=require('./verify_eight_seven_chords.js');
const assert=require('node:assert/strict');
for(const kind of process.argv.slice(2).length?process.argv.slice(2):['one','threeOld']){const z=twoTriangleProfiles(integerPolynomials(),kind);assert.equal(z.generics,9);if(kind==='one')assert.equal(z.exceptionalUpper,15);console.log(JSON.stringify(z));}
