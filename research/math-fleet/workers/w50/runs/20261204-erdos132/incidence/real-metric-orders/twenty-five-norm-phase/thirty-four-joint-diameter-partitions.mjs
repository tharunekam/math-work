import {pathToFileURL} from "node:url";
import {localShapes,aggregate,unit} from "./two-large-digit-joint-partitions.mjs";
import {binaryRow} from "./thirty-three-joint-diameter-matching.mjs";
function solve34(B,A,tiny,n){
 const small=Array.isArray(tiny)?tiny:[tiny];const da=A-13,db=B-13,L=n+1,total=[...small,A,B].reduce((z,m)=>z+m*(m-1)/2,0),max=total-7*L,dmin=da+db,slack=max-dmin,full=slack===0;
 if(slack<0)return {B,A,tiny,n,L,max,dmin,slack,scalar:0,rows:[]};
 const b=localShapes(B,db,full),a=localShapes(A,da,full);a.push({w:[A],k:7,c:1,alloc:[[da]]});
 let tp=[[]];for(const size of small){const next=[];function part(w,v,m){if(v===0){next.push(w);return;}for(let z=m;z<=v;z++)part([...w,z],v-z,z);}for(const w of tp)part(w,size,1);tp=next;}
 const received=[];let scalar=0;for(const z of b)for(const y of a)if(z.k===y.k)for(const tinyW of tp){const k=z.k,c=z.c;if(k===1&&tinyW.some(x=>x>2))continue;
 const rows=[...y.w,...z.w,...tinyW].sort((a,b)=>a-b),E=rows.reduce((s,m)=>s+m*(m-1)/2,0);
 if(E<L*(k-1)+dmin||total-E<L*c||total-E>L*c+slack)continue;
 if(k>=2&&rows.reduce((s,m)=>s+Math.min(unit[m],Math.floor(3*m/2)),0)<L)continue;
 scalar++;if(!aggregate(k,rows,L,Math.min(max,E-(k-1)*L),L+slack))continue;
 received.push({bw:z.w,aw:y.w,k,c,E,tinyW,two:tinyW.reduce((a,x)=>a+x*(x-1)/2,0)});
 }
 return {B,A,tiny,n,L,max,dmin,slack,scalar,rows:received};}

const G9=[1,3,5,7,9,12,13,16,19,99,99];
function rows9(m,k,c){const out=[];function go(w,v,lo){if(v){if(w.length>=G9[c])return;for(let i=lo;i<=Math.min(v,G9[k]);i++)go([...w,i],v-i,i);return;}const s=w.length,M=w.at(-1);if(s>1&&M===1&&s>=17)return;if(s>=16&&M>1)return;
if(k===1&&M>3||k===1&&M===3&&w.filter(z=>z>1).length>1)return;
if(k===1&&s>=8){const marks=w.filter(v=>v===2).length;if(marks>=5&&c<=8||marks>=4&&c<=7)return;}
if(c===1&&s>1&&m>=17){if(M>=3&&s!==2)return;if(M>=3&&w[0]!==1)return;if(M>2*k+1)return;if(M===17&&k===8)return;}
const E=w.reduce((z,d)=>z+d*(d-1)/2,0),reserve=w.reduce((z,v)=>z+Math.max(0,v-G9[k-1]),0);out.push({w,E,reserve});}go([],m,1);return out;}
function joint9(A,B){const L=A+B+2,total=(A*(A-1)+B*(B-1))/2,Dcap=total-8*L,out=[];let budgets=0;
 for(let k=1;k<=8;k++){const c=9-k,a=rows9(A,k,c),b=rows9(B,k,c);for(const x of a)for(const y of b){if(x.w.length+y.w.length===2)continue;const E=x.E+y.E,rs=Math.max(1,x.reserve+y.reserve),rows=[...x.w,...y.w].sort((a,b)=>a-b);if(rs>Dcap||E<(k-1)*L+rs||total-E<c*L||total-E>c*L+Dcap-rs)continue;
 if(k>=2&&rows.reduce((n,r)=>n+Math.min(unit[r]??(r*(r-1)/2),Math.floor(3*r/2)),0)<L)continue;
 budgets++;if(!aggregate(k,rows,L,Math.min(Dcap,E-(k-1)*L),L+Dcap-rs))continue;
 out.push({a:x.w,b:y.w,k,c,E,rs});
 }}return {A,B,L,total,Dcap,budgets,out};}
export {solve34 as jointEight, joint9 as jointNine, rows9 as nineHueParentRows};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const eight=[];for(const input of [[19,16,2,37],[18,17,2,37],[19,15,3,37],[18,16,3,37],[17,17,3,37],[19,14,4,37],[19,17,1,37],[18,18,1,37],[19,16,2,40],[18,17,2,40],[19,17,1,40],[18,18,1,40],[19,17,1,41],[18,18,1,41],[19,17,1,42],[18,18,1,42]]){const o=solve34(...input),counts={},unresolved=o.rows.filter(r=>{counts[r.k]=(counts[r.k]||0)+1;if(r.k===1&&(r.bw.length>=8&&r.bw.filter(x=>x===2).length>=4||r.bw.filter(x=>x===2).length>=6))return false;if(r.k===2&&!["P","R"].some(t=>binaryRow(o,r,t)))return false;if(r.k===7)return false;return true;});if(unresolved.length)throw Error("eight-hue residual");eight.push({input,scalar:o.scalar,afterAggregates:counts,remaining:0});}
const nine=[];for(const [a,b]of [[16,20],[17,19],[18,18]]){const o=joint9(a,b);for(const r of o.out){const chunks=[...r.a,...r.b].filter(z=>z===4).length;if(r.k!==2||chunks<3||3*chunks<=o.Dcap)throw Error("unresolved pentagonal or nonbinary row");if(![r.a,r.b].some(w=>{const R=w.filter(z=>z===4).length;return R>=2&&w.length>=5||R>=3&&w.length>=4;}))throw Error("unresolved rhombus support");}nine.push({a,b,scalar:o.budgets,afterAggregates:o.out.length,remaining:0});}console.log(JSON.stringify({eight,nine},null,2));

}
