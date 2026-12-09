import {readFileSync} from "node:fs";
function fixedFamilies(input){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const inv=(a,m)=>{let u=a,v=m,x=1,y=0;while(v){let n=Math.floor(u/v);[u,v]=[v,u%v];[x,y]=[y,x-n*y]}if(u!==1)throw Error("no modular inverse");return(x%m+m)%m};
 const C=278460,tab=new Map();
 for(const [r,s,t] of input) {
   if(!(Number.isSafeInteger(r)&&r>0&&Number.isSafeInteger(s)&&s>0&&Number.isSafeInteger(t)&&t>0))continue;
   const q=5*r*s*t-1;if(q<=108||108*(5*s*s*t)>(q-108)*2241206)continue;
   const g=gcd(q,C),m=q/g;if((r+s)%g!==0||m===1)continue;
   const rem=Number((BigInt(m)-BigInt((r+s)/g)*BigInt(inv((r*(C/g))%m,m))%BigInt(m))%BigInt(m));
   let row=tab.get(m);if(!row){row=new Map();tab.set(m,row)}
   if(!row.has(rem))row.set(rem,[r,s,t]);
 }
 return [...tab].map(([m,v])=>({m,v})).sort((a,b)=>b.v.size/b.m-a.v.size/a.m||a.m-b.m);
}

function makeVaughanRules(maximum,canonicalMasks) {
  const sieve=new Uint8Array(maximum+2);for(let i=2;i*i<=maximum+1;i++)if(!sieve[i])for(let k=i*i;k<=maximum+1;k+=i)sieve[k]=1;
  const masks=new Map(canonicalMasks.map(([p,b])=>[p,BigInt(b)]));
  const gcd=(a,b)=>b?gcd(b,a%b):a,inv=(a,m)=>{let u=a,v=m,x=1,y=0;while(v){const n=Math.floor(u/v);[u,v]=[v,u%v];[x,y]=[y,x-n*y]}return(x%m+m)%m};
  function divisors(n){const a=[];for(let d=1;d*d<=n;d++)if(n%d===0){a.push(d);if(d*d!==n)a.push(n/d)}return a.sort((a,b)=>a-b)}
  const C=278460,rows=[];
  for(let q=19;q<=maximum;q+=5){
    if(sieve[q]||C%q===0)continue;const h=(q+1)/5,cs=inv(C%q,q),mark=new Map();
    for(const r of divisors(h)){const ri=inv(r,q);
      for(const s of divisors(h/r)){if(gcd(r,s)!==1)continue;const a=(q-(s*ri)%q)%q;if(masks.has(q)&&!(masks.get(q)>>BigInt(a)&1n))continue;
        const kr=((a-1+q)*cs)%q;if(!mark.has(kr))mark.set(kr,[r,s,h/(r*s)]);}
    }
    const den=masks.has(q)?masks.get(q).toString(2).split("1").length-1:q;
    if(mark.size)rows.push({q,mark,effect:mark.size/den});
  }
  rows.sort((a,b)=>b.effect-a.effect||a.q-b.q);return rows;
}

function assignSmall(fix, hard, seed, rules) {
 const payload=[],rest=[];
 for(const k of hard){
   let tuple;
   for(const b of seed){tuple=b.v.get(k%b.m);if(tuple)break}
   if(!tuple){for(const row of rules){const hit=row.mark.get(k%row.q);if(hit&&108*5*hit[1]**2*hit[2]<=(row.q-108)*2241206){tuple=hit;break}}}
   if(tuple)payload.push([k,...tuple]);else rest.push(k);
 }
 return {payload,rest};
}

function tailSolve(input,low,high) {
 let active=input.slice(),maxQ=low;const results=[];
 const marked=new Uint8Array(high+1);for(let p=2;p*p<=high;p++)if(!marked[p])for(let j=p*p;j<=high;j+=p)marked[j]=1;
 for(let q=low+1;q<=high&&active.length;q++){if(q%5!==4||marked[q])continue;
   const h=(q+1)/5,div=[];
   for(let r=1;r*r<=h;r++)if(h%r===0){div.push(r);if(r*r!==h)div.push(h/r)}
   div.sort((a,b)=>a-b);const rest=[];
   for(const k of active){const n=(278460*(k%q)+1)%q;let found=false;
     for(const r of div){const s=(q-r*n%q)%q;
       if(!s||s>h/r||h%(r*s)!==0)continue;
       const t=h/(r*s);
       if(108n*5n*BigInt(s)**2n*BigInt(t)>BigInt(q-108)*2241206n)continue;
       results.push([k,r,s,t]);found=true;maxQ=q;break;
     } if(!found)rest.push(k);
   }active=rest;
 }return {results,uncovered:active,maxQ};
}

function verifyLocal(k,r,s,t) {
 if(![k,r,s,t].every(v=>Number.isSafeInteger(v)&&v>0))throw Error("not a positive integral certificate");
 const [K,R,S,T]=[k,r,s,t].map(BigInt),n=278460n*K+1n,q=5n*R*S*T-1n,h=(R*n+S)/q,x=S*T*h,d=5n*x-n;
 if(q<=108n||108n*5n*S*S*T>(q-108n)*2241206n||q*h!==R*n+S||d<=0n||108n*d>n||3n*x>n||x%S!==0n||x%h!==0n||(S+h)%d!==0n||q*d!==n+5n*S*S*T)throw Error("invalid first-weighted 108-bound "+[k,r,s,t]);
 return {q,n,x,d};
}
const [fixturePath,...scanFiles]=process.argv.slice(2),fixture=JSON.parse(readFileSync(fixturePath,"utf8"));
const input=scanFiles.flatMap(path=>readFileSync(path,"utf8").trim().split("\n").map(JSON.parse));
const hard=input.flatMap(row=>row.hard),seed=fixedFamilies(fixture.palette),small=makeVaughanRules(100000,[]).filter(row=>row.q>108);
const {payload,rest}=assignSmall(fixture,hard,seed,small),tail=tailSolve(rest,100000,15000000);
if(tail.uncovered.length)throw Error("uncovered: "+tail.uncovered.join(","));
for(const row of [...payload,...tail.results].sort((a,b)=>a[0]-b[0])){verifyLocal(...row);console.log(JSON.stringify(row))}
