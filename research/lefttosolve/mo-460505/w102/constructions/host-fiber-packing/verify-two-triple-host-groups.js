// Physical-subspace replay of the two triple groups obstruction.
const mod=x=>(x%3+3)%3;
const assert=(x,m)=>{if(!x)throw Error(m)};
const R=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
const M=R.flatMap(a=>R.map(b=>[a,b]));
const Q=[[1,0],[0,1],[1,1],[1,2]];
const Z=[[0,0],[0,0]],I=[[1,0],[0,1]];
const dot=(a,b)=>mod(a[0]*b[0]+a[1]*b[1]);
const code=a=>a.reduce((n,x)=>3*n+x,0);
const decode=n=>Array.from({length:5},(_,i)=>Math.floor(n/3**(4-i))%3);
const norm=a=>{const s=a.find(x=>x!==0);return code(a.map(x=>mod(s*x)));};
function host(m,dir){
 let out=[];
 for(const q of Q)for(let v=0;v<3;v++){
 const a=dot(m[0],q),b=dot(m[1],q);
 out.push(code((dir===0?[v,a,b]:[a,v,b]).concat(q)));
 }
 return new Set(out);
}
const disjoint=(a,b)=>{for(const x of a)if(b.has(x))return false;return true;};
const cross=(a,b)=>[...a].filter(x=>b.has(x));
const H=[[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[1,1,1,0,0]].map(code);
const A0=host(Z,0), A1=host(I,0);
const A2=M.map(m=>host(m,0)).filter(h=>disjoint(h,A0)&&disjoint(h,A1));
assert(A2.length===27,"normalized third host count");
const BAll=M.map(m=>host(m,1));
const conflict=Array.from({length:243},()=>Array(243));
for(let i=1;i<243;i++)for(let j=1;j<243;j++){
 const a=decode(i),b=decode(j);
 if(norm(a)===norm(b))continue;
 conflict[i][j]=[norm(a.map((x,k)=>mod(x+b[k]))),norm(a.map((x,k)=>mod(x-b[k])))];
}
function cap(raw){
 const A=raw.map(x=>norm(decode(x)));
 const s=new Set(A);if(s.size!==A.length)return false;
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)
 if(conflict[A[i]][A[j]].some(x=>s.has(x)))return false;
 return true;
}
let matrices=0,triples=0,survivors=0,pairs=0,pairSurvivors=0;
for(const a of A2){
 const A=[A0,A1,a];
 const B=BAll.map(b=>({b,ps:A.map(h=>cross(h,b))})).filter(x=>x.ps.every(s=>s.length===1)).map(x=>({b:x.b,p:x.ps.flat()}));
 matrices+=B.length;
 for(let i=0;i<B.length;i++)for(let j=0;j<i;j++){
 if(!disjoint(B[i].b,B[j].b))continue;
 pairs++; if(cap(H.concat(B[i].p,B[j].p)))pairSurvivors++;
 for(let k=0;k<j;k++){
 if(!disjoint(B[i].b,B[k].b)||!disjoint(B[j].b,B[k].b))continue;
 triples++;
 if(cap(H.concat(B[i].p,B[j].p,B[k].p)))survivors++;
 }
 }
}
const result={normalized_third_hosts:A2.length,eligible_B_hosts:matrices,structural_pairs:pairs,pair_cap_survivors:pairSurvivors,structural_triples:triples,triple_cap_survivors:survivors};
assert(matrices===1458&&pairs===21870&&pairSurvivors===270&&triples===112428&&survivors===0,"census");

console.log(JSON.stringify(result,null,2));
