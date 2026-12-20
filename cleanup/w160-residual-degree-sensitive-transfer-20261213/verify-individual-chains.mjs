// Re-express the archived mixed-region witnesses using individual half certificates only.
import {readFileSync,writeFileSync} from 'node:fs';
const rows=readFileSync(process.argv[2],'utf8').split("\n").filter(s=>s.trim().startsWith("⟨")&&s.includes("#[")&&s.split("#[").length===3).map(s=>s.match(/\d+/g).map(BigInt));
const cs=JSON.parse(readFileSync(process.argv[3],'utf8')),data=JSON.parse(readFileSync(process.argv[4],'utf8')),K=1000000n;
if(rows.length!==524||cs.rows.length!==524||cs.denominator!==Number(K)||data.witnesses.length!==440)throw Error("shape");
const cap=rows.map(([n,...t])=>t.slice(0,16).map((v,h)=>v+t[h+16]));
function region(j,k,i,z){const [n,...t]=rows[i],m=rows[j][0],l=rows[k][0];const c=cs.rows[i];let rr=z===0?c.left:c.right;if(!rr.usable)return null;const Q=BigInt(rr.deficitUnits)*n*m*l;const A=t.slice(z*16,z*16+16).map((v,h)=>K*(v*m-cap[j][h]*n)*l),B=t.slice(z*16,z*16+16).map((v,h)=>K*(v*l-cap[k][h]*n)*m);return {A,B,Q}}
function good(r,[p,d]){if(!r||d<=0n)return false;return r.A.reduce((sum,a,h)=>{let v=a*(d-p)+r.B[h]*p;return sum+(v>0n?v:0n)},0n)<=r.Q*d}
function exitAt(r,lo,hi){let [p,d]=hi;for(let it=0;it<=18;it++){let u=0n,v=0n;for(let h=0;h<16;h++){if(r.A[h]*(d-p)+r.B[h]*p>0n){u+=r.A[h];v+=r.B[h]}}if(u*(d-p)+v*p<=r.Q*d)return [p,d];let np=r.Q-u,nd=v-u;if(nd<=0n||np*d>=p*nd||np*lo[1]<lo[0]*nd)throw Error("invalid cut");p=np;d=nd}throw Error("no convergence")}
let replaced=[],count=0,checks=0,output=[],seen=new Set();
for(const w of data.witnesses){let out=[];if(w.j>=w.k||seen.has(w.j+":"+w.k))throw Error("duplicate pair");seen.add(w.j+":"+w.k);
 for(const [i,z,...ss] of w.chain){let [p,d,q,e]=ss.map(BigInt),lo=[p,d],hi=[q,e];if(z!==2){out.push([i,z,...ss]);continue}const rs=[region(w.j,w.k,i,0),region(w.j,w.k,i,1)];const a=rs.findIndex(x=>good(x,lo));if(a<0)throw Error("no left");let newParts;if(good(rs[a],hi)){newParts=[[i,a,...ss]]}else{const mid=exitAt(rs[a],lo,hi);if(!good(rs[1-a],mid)||!good(rs[1-a],hi))throw Error("no overlap");newParts=[];if(mid[0]*d>p*mid[1])newParts.push([i,a,...lo.map(String),...mid.map(String)]);newParts.push([i,1-a,...mid.map(String),...hi.map(String)])}out.push(...newParts);replaced.push({j:w.j,k:w.k,original:[i,z,...ss],replacement:newParts})}
 let [prev,den]=[0n,1n];for(const [i,z,...ss] of out){let [p,d,q,e]=ss.map(BigInt);if(z!==0&&z!==1)throw Error("not individual");let rg=region(w.j,w.k,i,z);if(d<=0n||e<=0n||p*den!==prev*d||q*d<=p*e||!good(rg,[p,d])||!good(rg,[q,e]))throw Error("verification");prev=q;den=e;checks+=2;count++}if(prev!==den)throw Error("endpoint");output.push({j:w.j,k:w.k,chain:out})}
const usable=cs.rows.reduce((n,x)=>n+ +x.left.usable + +x.right.usable,0);
if(usable!==1042||output.length!==440||count!==1324||checks!==2648||replaced.length!==2)throw Error("census");
console.log(JSON.stringify({usable,previous:1566,witnesses:output.length,intervals:count,checks,replaced},null,2));
if(process.argv[5])writeFileSync(process.argv[5],JSON.stringify(output)+'\n');
