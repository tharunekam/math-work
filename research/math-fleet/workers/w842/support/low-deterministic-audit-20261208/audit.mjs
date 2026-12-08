import {readFileSync} from "node:fs";
const raw=readFileSync(new URL("../finite-low-bridge-20261208/finite-gaps.csv",import.meta.url),"utf8");
function solve(raw) {
 const rows=raw.trim().split("\n").slice(1).map(s=>s.split(",").map(Number));
 const max=Math.max(...rows.map(r=>r[2]));
 const spf=new Uint32Array(max+1),prev=new Uint32Array(max+1);
 for(let i=2;i<=max;i++){if(!spf[i]){for(let j=i;j<=max;j+=i)if(!spf[j])spf[j]=i;}prev[i]=spf[i]===i?i:prev[i-1];}
 function div(n){let ds=[1];while(n>1){const p=spf[n],k=ds.length;let pow=1;while(n%p===0){n/=p;pow*=p;for(let i=0;i<k;i++)ds.push(ds[i]*pow);}}return ds.sort((a,b)=>a-b);}
 function search(m,c){for(let r=1;r<=12;r++)for(let h=1;h<=4;h++){const L=m-h-r,P=c-h-r;const ld=div(L);for(const a of div(P)){const b=P/a;if(a<2||b<2||a>=L||b>=L)continue;const ell=Math.ceil(L/a);if(ell>b)continue;if(ld.some(d=>d<=a&&L/d<=b))continue;if(r===1)return [h,r,a,b,ell,0];const q=prev[ell-1];if(q>=2&&r<=q+1&&b<=q*q)return [h,r,a,b,ell,q];if(r===2){let cap=17,cl=3;while(cap<b){cap*=17;cl*=3;}if(ell>cl)return [h,r,a,b,ell,-1];}}}return null;}
 const residues=new Set(Array.from({length:16},(_,i)=>(i+1)**2%17));let four=0;
 for(let a=0;a<17;a++)for(let b=a+1;b<17;b++)for(let c=b+1;c<17;c++)for(let d=c+1;d<17;d++){const vs=[a,b,c,d];let k=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)k+=Number(residues.has((vs[j]-vs[i]+17)%17));if(k===0||k===6)throw Error("Paley");four++;}
 let counts={one:0,plane:0,paley:0,unresolved:0};let seen=new Set(),paley=[],unresolved=[],hist={},targets=new Set();
 for(const [m,first,last] of rows){if(!(m>=3531&&m<=14302&&first>25*m&&last<512*m&&(last-first)%6===0&&(first-m)%3===0))throw Error("bad progression");for(let c=first;c<=last;c+=6){const key=m+":"+c;if(seen.has(key))throw Error("duplicate");seen.add(key);targets.add(m);const w=search(m,c);if(!w){counts.unresolved++;unresolved.push([m,c]);continue;}const [h,r,a,b,ell,q]=w,L=m-h-r;if(c!==h+r+a*b||a<2||b<2||a>=L||b>=L||ell!==Math.ceil(L/a)||ell>b)throw Error("bad witness");if(div(L).some(d=>d<=a&&L/d<=b))throw Error("divisor");if(q===0){if(r!==1)throw Error("one");counts.one++;}else if(q>0){if(spf[q]!==q||q>=ell||r>q+1||q>=b||b>q*q)throw Error("plane");counts.plane++;}else{let cap=17,cl=3;while(cap<b){cap*=17;cl*=3;}if(r!==2||ell<=cl)throw Error("Paley threshold");counts.paley++;paley.push([m,c,...w]);}hist[r]=(hist[r]||0)+1;}}
 return {progressions:rows.length,targets:targets.size,pairs:seen.size,max,four,counts,hist,paley,unresolved};
}
const start=Date.now();const out=solve(raw);const elapsed=Date.now()-start;
console.log(JSON.stringify({blob:"ee226c80a87e35b41f82b53ff89a3b605cd599f1",elapsed_ms:elapsed,...out,paley:out.paley.slice(0,8),unresolved:out.unresolved.slice(0,15),paley_count:out.paley.length,unresolved_count:out.unresolved.length}));
if(process.argv.includes("--full"))console.log(JSON.stringify(out));
