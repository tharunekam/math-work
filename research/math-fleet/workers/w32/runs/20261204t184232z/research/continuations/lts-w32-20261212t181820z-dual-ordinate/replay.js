// Run with node replay.js. Independent expanded-norm arithmetic.
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function one(P,Q,M,h){
 const p=BigInt(P),q=BigInt(Q),d=p*q, pp=p*p,qq=q*q;
 const rows=[];for(let x=0;x<M;x++)for(let k=1;k<=h;k++)for(const s of [-1,1])rows.push([BigInt(x),BigInt(k*s)]);
 const n=rows.length;
 const vals=[new Set(),new Set()], mins=[n,n], gs=[0n,0n];
 let cert=0, overlaps=0;
 for(const [x,k] of rows){
  const pin=[new Set(),new Set()];
  for(const [u,l] of rows){
   const common=(x*x+u*u)*d*d+k*k*pp*pp+l*l*qq*qq;
   const a=common-2n*(x*u+k*l)*d*d;
   const c=common+2n*x*l*d*qq-2n*k*u*pp*d;
   if(a<=0n||c<=0n)throw Error("not disjoint");
   // Independent decoder: both residues must equal the indicated squares times a unit.
   if((a-k*k*pp*pp)%(qq)!==0n||(a-l*l*qq*qq)%(pp)!==0n)throw Error("decoder");
   cert++;
   for(const [i,v] of [a,c].entries()){pin[i].add(v);vals[i].add(v)}
  }
  for(let i=0;i<2;i++)mins[i]=Math.min(mins[i],pin[i].size);
 }
 for(let k=1;k<=h;k++)for(let l=1;l<=h;l++)for(let z=0;z<M;z++)for(let w=0;w<z;w++)if(z*z-w*w===4*k*l)overlaps++;
 for(let i=0;i<2;i++)for(const v of vals[i])gs[i]=gcd(gs[i],v);
 const out=vals.map((s,i)=>[s.size,mins[i],Number(gs[i])]);
 if(out[0][0]!==2*M*h*h-overlaps||out[0][2]!==1)throw Error("formula");
 return {P,Q,M,h,n,constructed:out[0],control:out[1],overlaps,edges:2*n*n,decoderChecks:cert};
}
function main(){const cases=[];for(const [P,Q] of [[505,1417],[5045,17221],[5054545,14222429]])for(const [M,h] of [[4,2],[8,3],[16,4],[24,6],[32,8]])cases.push(one(P,Q,M,h));return cases}
console.log(JSON.stringify(main()));
