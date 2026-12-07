import fs from 'node:fs';
import assert from 'node:assert/strict';
function halves10(){const v3=[[1,1,1],[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],v2=[[0,1,1],[1,0,1],[1,1,0],[0,0,2],[0,2,0],[2,0,0]],group=(opts,n,want=null)=>{const res=[];function rec(L,i,s,d){if(L.length===n){if(!want||s.every((x,j)=>x===want[j]))res.push({L,s,d});return;}for(let z=i;z<opts.length;z++){const r=opts[z],ds=d.map((x,j)=>x+Number(r[j]===2)),ss=s.map((x,j)=>x+r[j]);if(ds.some(x=>x>2)||want&&ss.some((x,j)=>x>want[j]))continue;rec([...L,r],z,ss,ds);}}rec([],0,[0,0,0],[0,0,0]);return res;},P=group(v3,6,[6,6,6]),L=group(v2,3),R=group(v3,3),out=[];for(const a of P)for(const b of L)for(const c of R){if(a.d.some((z,j)=>z+b.d[j]+c.d[j]!==2)||b.s.some((z,j)=>z+c.s[j]!==5))continue;const rows=[...a.L,...b.L,...c.L];if([0,1,2].some(i=>[0,1,2].some(j=>j<i&&rows.reduce((s,r)=>s+r[i]*r[j],0)!==8)))continue;out.push(rows);}return out;}

function halfNormalize(H){const P=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];const map=new Map;for(const T of H){const k=P.map(p=>{const x=T.map(r=>p.map(i=>r[i]).join(''));return x.slice(0,6).sort().concat(x.slice(6,9).sort(),x.slice(9).sort()).join('/');}).sort()[0];if(!map.has(k))map.set(k,k.split('/').map(r=>Array.from(r).map(Number)));}return [...map.values()];}

function c10TogetherM(halves){const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],set=new Map;let leaves=0,raw=0;const live=[];for(let a=0;a<halves.length;a++)for(let b=0;b<=a;b++){const L=halves[a],rb=halves[b],right=[...rb.slice(0,6),...rb.slice(9),...rb.slice(6,9)],keys=right.map(q=>q.join('')),left=L.map(q=>q.join('')),q=[],gram=Array(9).fill(0);function rec(i,used){if(i===12){leaves++;if(gram.some(x=>x!==10))return;raw++;let rows=L.map((r,i)=>[...r,...right[q[i]]]);let forms=[];for(let side=0;side<2;side++)for(const p of perm)for(const v of perm){const ord=[...p.map(x=>3*side+x),...v.map(x=>3*(1-side)+x)],S=rows.map(r=>ord.map(k=>r[k]).join(''));forms.push(S.slice(0,6).sort().join('/')+';'+S.slice(6).sort().join('/'));}let k=forms.sort()[0];if(!set.has(k))set.set(k,k.split(/[;/]/).map(v=>Array.from(v).map(Number)));return;}const lo=i<6?0:i<9?6:9,hi=i<6?6:i<9?9:12;let prev='';for(let j=lo;j<hi;j++){const bit=1<<j;if(used&bit||prev===keys[j])continue;prev=keys[j];if(i>lo&&left[i]===left[i-1]&&keys[j]<keys[q[i-1]])continue;const u=L[i],v=right[j];let ok=true;for(let k=0;k<9;k++)if(gram[k]+u[Math.floor(k/3)]*v[k%3]>10)ok=false;if(!ok)continue;for(let k=0;k<9;k++)gram[k]+=u[Math.floor(k/3)]*v[k%3];q[i]=j;rec(i+1,used|bit);for(let k=0;k<9;k++)gram[k]-=u[Math.floor(k/3)]*v[k%3];}}rec(0,0);}return{raw,leaves,M:[...set.values()]};}

function canonTogether(M){const P=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],forms=[];for(let s=0;s<2;s++)for(const a of P)for(const b of P){const p=[...a.map(k=>k+3*s),...b.map(k=>k+3*(1-s))],v=M.map(r=>p.map(i=>r[i]).join(''));forms.push(v.slice(0,6).sort().join('/')+';'+v.slice(6).sort().join('/'));}return forms.sort()[0];}

function c10Setup(M){const R=M,profiles=[];for(let mask=0;mask<64;mask++){const D=Array.from({length:12},()=>Array(6).fill(0));for(let c=0;c<6;c++){let f=(mask>>c)&1;for(let k=0;k<12;k++)if(R[k][c]===2){D[k][c]=f?1:3;f^=1;}}if(D.some(r=>r.some((x,j)=>x&&r.slice(j+1).includes(x))))continue;profiles.push(D);}return{R,profiles};}

function c10OriginSearch(M,ds,order,anchorId=-1,limit=1e8,maxdepth=6){const R=M,shape=R.map((r,k)=>r.map((n,c)=>n===0?[]:n===1?[0]:[0,ds[k][c]])),X=Array.from({length:6},()=>Array(12).fill(-1)),dmask=(i,j)=>Math.floor(i/3)===Math.floor(j/3)?990:1023,stats={nodes:0,stages:Array(7).fill(0),short:0,leaves:0},states=[],A0=order[0];for(let r=0;r<12;r++)if(R[r][A0])X[A0][r]=0;let cut=false,hit=null;
function extend(k){if(cut||hit)return;stats.stages[k]++;if(k===maxdepth){stats.leaves++;if(k===6)hit=X.map(r=>r.slice());return;}const c=order[k],prev=order.slice(0,k),taken=new Uint16Array(k),target=prev.map(j=>dmask(j,c)),gauge=prev.some(x=>Math.floor(x/3)===Math.floor(c/3))?5:1;let gauged=false;const rows=[];for(let r=0;r<12;r++)if(R[r][c]){const neigh=prev.map((j,i)=>R[r][j]?i:-1).filter(j=>j>=0),opts=[];let cap=!neigh.length?1:gauged?10:gauge;if(neigh.length)gauged=true;for(let s=0;s<cap;s++){const v=new Uint16Array(k);let ok=true;for(let z of neigh){const p=prev[z];for(let a of shape[r][p])for(let b of shape[r][c]){let bit=1<<((s+b-X[p][r]-a+20)%10);if((v[z]&bit)||!(target[z]&bit)){ok=false;break;}v[z]|=bit;}if(!ok)break;}if(ok)opts.push([s,v]);}if(!opts.length){stats.short++;return;}rows.push({r,opts});}let serial=0;function assign(left){if(cut||hit)return;if(++stats.nodes>limit){cut=true;return;}if(!left.length){if(taken.some((v,i)=>v!==target[i]))throw Error('pair cover');if(k===1){const id=serial++;if(anchorId===-2){states.push(X[c].slice());return;}if(anchorId>=0&&id!==anchorId)return;}extend(k+1);return;}let best=null,bi=0;for(let t=0;t<left.length;t++){let q=left[t],op=[];for(let rr of q.opts){let ok=true;for(let i=0;i<k;i++)if(taken[i]&rr[1][i]){ok=false;break;}if(ok)op.push(rr);if(best&&op.length>=best.length)break;}if(!op.length)return;if(!best||op.length<best.length){best=op;bi=t;}}const row=left[bi].r,nxt=left.slice();nxt.splice(bi,1);for(let[s,v]of best){X[c][row]=s;for(let i=0;i<k;i++)taken[i]|=v[i];assign(nxt);for(let i=0;i<k;i++)taken[i]^=v[i];X[c][row]=-1;if(cut||hit)return;}}assign(rows);}extend(1);return{stats,states,cut,hit};}
const read = p => JSON.parse(fs.readFileSync(new URL(p,import.meta.url)));
const cases=read('./cases.json');
if(process.argv[2]==='matrices') {
 const H=halves10(),N=halfNormalize(H),z=c10TogetherM(N);
 const old=read('../fixed-six/layers.json').map(w=>canonTogether(w.matrix));
 assert.deepEqual([H.length,N.length,z.raw,z.M.length],[32,10,119,25]);
 const remainder=z.M.map((M,j)=>({M,j})).filter(q=>!old.includes(canonTogether(q.M)));
 assert.deepEqual(remainder.map(q=>[q.j,q.M]),cases.map(q=>[q.j,q.matrix]));
 console.log(JSON.stringify([H.length,N.length,z.raw,z.M.length,old.length,remainder.length]));
} else {
 const w=cases.find(x=>x.j===Number(process.argv[2]));assert(w);
 const {profiles}=c10Setup(w.matrix);assert.equal(profiles.length,2*w.profiles);
 let n=0;const total=Array(8).fill(0);
 for(let t=0;t<w.profiles;t++){
  const ds=profiles[t], anchors=c10OriginSearch(w.matrix,ds,w.order,-2,Infinity);assert(!anchors.cut);
  const other=profiles.at(-1-t);assert.deepEqual(other,ds.map(r=>r.map(v=>v?4-v:0)));
  for(let a=0;a<anchors.states.length;a++){
   const q=c10OriginSearch(w.matrix,ds,w.order,a,Infinity);assert(!q.cut);assert.equal(q.hit,null);n++;
   for(const [i,v] of [q.stats.nodes,...q.stats.stages].entries())total[i]+=v;
  }
 }
 assert.equal(n,w.anchors);assert.deepEqual(total,w.totals);console.log(JSON.stringify({j:w.j,n,total}));
}
