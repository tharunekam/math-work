import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
function audit(rows,data){const V=Array.from({length:16},(_,k)=>k),E=V.flatMap(i=>V.filter(j=>j<i&&((rows[i]>>j)&1)).map(j=>[i,j])),bit=(m,k)=>(m>>k)&1;function need(v,why){if(!v)throw Error(why)}
 const actual=[];for(let m=0;m<65536;m++){const vs=V.filter(v=>bit(m,v));if(vs.length===5&&vs.every(i=>vs.filter(j=>bit(rows[i],j)).length===2))actual.push(m)}
 need(JSON.stringify(actual)===JSON.stringify(data.cycles)&&actual.length===158,"incomplete original pentagon enumeration");
 const n=actual.length, nu=data.uniform_masks.length;need(data.triangles.length===n*(n-1)/2&&data.split_triangles.length===12,"wrong pair table");
 function unpack(code){need(Number.isSafeInteger(code)&&code>=0&&code<3**16,"bad occupancy encoding");return V.map(k=>Math.floor(code/3**k)%3)}
 function point(w,s,den){const c=w.map((x,i)=>x-s[i]);need(w.reduce((a,b)=>a+b,0)===den&&s.every((x,i)=>Number.isInteger(x)&&x>=0&&c[i]>=0)&&s.reduce((a,b)=>a+b,0)*2===den,"invalid half or complement");
 return{s,c,den,neighbors:[s,c].map(x=>V.map(i=>V.reduce((v,j)=>v+bit(rows[i],j)*x[j],0)))}} 
 const U=data.uniform_masks.map(m=>point(V.map(()=>1),V.map(i=>bit(m,i)),16));
 const W=actual.map(m=>V.map(k=>2*bit(m,k)));const P=data.cycle_half_base3.map((ps,i)=>{need(ps.length===10,"cycle witness bank");return ps.map(v=>point(W[i],unpack(v),10))});
 function polarized(A,B){return V.reduce((v,i)=>v+A.s[i]*B.neighbors[0][i]+A.c[i]*B.neighbors[1][i],0)}
 const direct=[],splits=[],max={uniform:0,mixedUniform:0,pentagonOrMiddle:0};let controls=0;
 function triangle(C,p,q){const vs=[C,p,q];for(let a=0;a<3;a++)for(let b=0;b<=a;b++){const x=vs[a],y=vs[b],v=polarized(x,y),key=a===0?"uniform":b===0?"mixedUniform":"pentagonOrMiddle";
 need(25*v<=2*x.den*y.den,"original polarized energy exceeds 1/25");max[key]=Math.max(max[key],v);controls++}}
 const splitMap=new Map(data.split_triangles.map(([i,j,a,b])=>[i*(i-1)/2+j,[a,b]]));need(splitMap.size===12,"duplicate split");
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const k=i*(i-1)/2+j,c=data.triangles[k];
 if(c>=0){need(!splitMap.has(k)&&Number.isSafeInteger(c)&&c<100*nu,"bad direct row");const u=c%nu,a=Math.floor(c/nu)%10,b=Math.floor(c/(10*nu));triangle(U[u],P[i][a],P[j][b]);direct.push(k)}
 else{const sp=splitMap.get(k);need(c===-1&&sp,"missing split");const middle=V.map(t=>(W[i][t]+W[j][t])/2);
 for(const [part,[u,l,z]]of sp.entries()){triangle(U[u],P[part===0?i:j][l],point(middle,unpack(z),10))}splits.push(k)}}
 need(direct.length===12391&&splits.length===12&&max.uniform<=20&&max.mixedUniform<=12&&max.pentagonOrMiddle<=8,"unexpected exact controls");
 return{original_edges:E.length,induced_pentagons:n,pairs:n*(n-1)/2,direct:direct.length,single_midpoint:splits.length,affine_triangles:direct.length+2*splits.length,
 polarized_self_and_mixed_controls:controls,exact_maxima:max,uniform_denominator:16,pentagon_and_midpoint_denominator:10,
 combined_unordered_bound:"1/25 - 3*u^2/3200 - u*(1-u)/200",minimum_of_the_two_unordered:"1/50 - 3*u^2/6400 - u*(1-u)/400"};}
const original=readFileSync(process.argv[2]);
if(createHash("sha256").update(original).digest("hex")!=="7c8663944199cc3efd5fcdd06e3752ea55c8a0c85dd03afe39664673506cd39e")throw Error("wrong canonical reduction");
const graph=JSON.parse(readFileSync(process.argv[3],"utf8"));
if(JSON.stringify(graph.rows)!=='[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]')throw Error("wrong original graph matrix");
console.log(JSON.stringify(audit(graph.rows,JSON.parse(readFileSync(process.argv[4],"utf8"))),null,2));
