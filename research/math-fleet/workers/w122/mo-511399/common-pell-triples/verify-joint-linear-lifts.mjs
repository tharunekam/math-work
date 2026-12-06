import {readFileSync} from 'node:fs';
function independentAudit(data){
 const mod=(a,p)=>(a%p+p)%p,qr=new Map;
 function prime(p){if(!Number.isInteger(p)||p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true;}
 function square(p,a){if(!qr.has(p)){const v=new Uint8Array(p);for(let j=0;j<p;j++)v[j*j%p]=1;qr.set(p,v);}return qr.get(p)[mod(a,p)]===1;}
 function pell(l,k){const mu=BigInt(l*l-1);let a=1n,b=0n,c=BigInt(l),d=1n;for(;k;k=Math.floor(k/2)){if(k%2)[a,b]=[a*c+mu*b*d,a*d+b*c];[c,d]=[c*c+mu*d*d,2n*c*d];}if(a*a-mu*b*b!==1n)throw Error('Pell');return b;}
 function ring(l,h,p){if(!prime(p)||p===2||p>50000)throw Error('Bad prime');const H=Number(h%BigInt(p)),D=H*(H+1)%p,N=(2*H+1)%p;
  function state(e){let a=1,b=0,c=N,d=2;for(;e;e=Math.floor(e/2)){if(e%2)[a,b]=[(a*c+(b*d%p)*D)%p,(a*d+b*c)%p];[c,d]=[(c*c+(d*d%p)*D)%p,2*c*d%p];}return [mod(l*a-(H+1)*b,p),mod(l*H*b-a,p)];}
  function period(k){const v=state(k);if(v[0]!==l%p||v[1]!==p-1)throw Error('Period');}
  function good(j){const S=state(j+1)[0],u=mod(2+((l-1)*H%p)*mod(S-l-2,p),p),v=mod(2+((l+1)*H%p)*mod(S-l+2,p),p);return square(p,u*((p+1)/2))&&square(p,v*((p+1)/2));}
  return {good,period};
 }
 const expected=[];for(let l=2;l<=24;l++){const m=(l*l-1)/(l%2?4:1);let prev=0,cur=1%m,k=1,n=0;while(n<8){if((cur+1)%m===0){expected.push([l,k]);n++;}const x=mod(2*l*cur-prev,m);prev=cur;cur=x;k++;}}
 if(expected.length!==data.models.length)throw Error('Model list length');
 const summary=[];for(let z=0;z<expected.length;z++){const r=data.models[z],l=r.lambda,h=pell(l,r.k),M=data.modulus;if(l!==expected[z][0]||r.k!==expected[z][1])throw Error('Enumeration');
  let a=h,b=BigInt(M);while(b)[a,b]=[b,a%b];const g=Number(a);if(g!==r.regularModulus)throw Error('Regular modulus');
  let active=[];for(let j=0;j<M;j++)if((4*((j+1)%g)*((j+1-l)%g))%g===0)active.push(j);
  if(active.length!==r.baseInitial)throw Error('Initial count');
  for(const [p,P,old,k]of r.base){if(M%P||old!==active.length)throw Error('Base count');const f=ring(l,h,p);f.period(P);const ok=Array.from({length:P},(_,j)=>f.good(j));active=active.filter(j=>ok[j%P]);if(active.length!==k)throw Error('Residues');}
  if(active.length!==r.baseRemaining)throw Error('Base terminal count');
  if(r.refinement){const t=r.refinement,q=t.q;if(!prime(q)||q<=2||h%BigInt(q)!==0n||M%q===0||t.period!==M*q)throw Error('Lift definition');const lifted=[];
   for(const i of active)for(let j=i;j<t.period;j+=M)if(((j+1)%q)*((j+1-l)%q)%q===0)lifted.push(j);
   active=lifted;if(active.length!==t.initial)throw Error('Lift count');
   for(const [p,old,k]of t.logs){if(old!==active.length)throw Error('Lift row');const f=ring(l,h,p);f.period(t.period);active=active.filter(j=>f.good(j));if(active.length!==k)throw Error('Lift survivors');}
   if(active.length!==t.remaining)throw Error('Lift terminal count');}
  if(r.closed!==(active.length===0))throw Error('Verdict');summary.push([l,r.k,active.length]);
 }
 return summary;
}
const data=JSON.parse(readFileSync(new URL('./joint-linear-lift-certificates.json',import.meta.url),'utf8'));
const rows=independentAudit(data),closed=rows.filter(r=>r[2]===0).length;
if(rows.length!==184||closed!==158)throw Error('Unexpected final totals');
console.log({rows:rows.length,closed});
