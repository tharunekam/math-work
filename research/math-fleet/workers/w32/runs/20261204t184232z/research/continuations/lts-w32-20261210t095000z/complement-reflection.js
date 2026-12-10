function construction(){
 const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b,conj=([a,b])=>[a,-b],prod=xs=>xs.reduce(mul,[1n,0n]),mod=(x,p)=>(x%p+p)%p,ck=(c,m)=>{if(!c)throw Error(m)},gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
 function block(start,k){const a=[];for(let p=start;a.length<k;p++)if(p%4===1&&prime(p))a.push(p);return a}
 function gp(p){for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return[BigInt(a),BigInt(b)]}throw Error("split")}
 function inv(a,p){let x=mod(a,p),r=p,u=1n,v=0n;while(r){let q=x/r;[x,r]=[r,x-q*r];[u,v]=[v,u-q*v]}ck(x===1n,"inverse");return mod(u,p)}
 function crt(ps,rs){let x=0n,m=1n;for(let i=0;i<ps.length;i++){let p=ps[i];x+=m*mod((rs[i]-x)*inv(m,p),p);m*=p}return x>m/2n?x-m:x}
 const neg=z=>z.map(x=>-x),str=z=>z.map(String),key=z=>z.join(",");
 function run(starts,bufferStarts){
   const blocks=starts.map(s=>block(s,4)),targets=blocks.flat(),buffer=bufferStarts.map(s=>block(s,1)[0]),ps=[...targets,...buffer];ck(new Set(ps).size===ps.length,"distinct primes");
   const Q=targets.reduce((a,p)=>a*BigInt(p),1n),U=buffer.reduce((a,p)=>a*BigInt(p),1n),q=Q*U,p0=BigInt(buffer[0]),delta=prod(buffer.slice(1).map(gp)),B=prod(buffer.map(gp)),W=mul(prod(targets.map(gp)),gp(buffer[0]));
   const roots=targets.map(p=>{const [a,b]=gp(p);return mod(-b*inv(a,BigInt(p)),BigInt(p))}),mods=[...targets.map(BigInt),p0];
   const rs=[],ts=[],H=[];
   for(let j=0;j<blocks.length;j++){
     const local=targets.map((p,i)=>Math.floor(i/4)===j?mod(-(W[0]+roots[i]*W[1])*inv(2n,BigInt(p)),BigInt(p)):0n);
     const r=crt(mods,[...local,0n]);rs.push(r);
     const t=[];
     for(let s=0;s<3;s++)t.push(crt(mods,[...targets.map((p,i)=>mod(local[i]*(i===4*j+s?-3n:1n)*inv(roots[i],BigInt(p)),BigInt(p))),0n]));
     t.push(-t.reduce((a,b)=>a+b,0n));ts.push(t);
     H.push(t.map(x=>mul(delta,[r,x])));
   }
   const hb=buffer.map((p,i)=>mul([Q,0n],prod(buffer.filter((_,j)=>i!==j).map(gp))));
   H.push(hb);
   let A=[{z:[0n,0n],t:[]}];for(let h of H)A=A.flatMap(a=>h.map((z,j)=>({z:add(a.z,z),t:[...a.t,j]})));
   const n=A.length,X=A.reduce((x,a)=>N(a.z)>x?N(a.z):x,0n),K=new Set(),P=new Map(),fingers=new Set(),labelProfiles=new Map(),pins=[];let g=0n,erased=0,pchecks=0;
   ck(new Set([...A.map(a=>key(a.z)),...A.map(a=>key(neg(a.z)))]).size===2*n,"disjoint");
   for(let i=0;i<n;i++){
     let pin=new Set();
     for(let j=0;j<n;j++){
       const a=A[i],b=A[j],z=add(a.z,b.z),L=N(z),l=String(L),profile=a.t.map((v,k)=>[Math.min(v,b.t[k]),Math.max(v,b.t[k])].join(":")).join("|");
       ck(L>0n,"positive");K.add(l);pin.add(l);g=gcd(g,L);if(P.has(profile))ck(P.get(profile)===l,"profile");else P.set(profile,l);
       if(!labelProfiles.has(l))labelProfiles.set(l,new Set());labelProfiles.get(l).add(profile);
       let f=[];for(let k=0;k<targets.length;k++){const jj=Math.floor(k/4),s=k%4,p=BigInt(targets[k]),both=a.t[jj]===s&&b.t[jj]===s;ck((L%p!==0n)===both,"fingerprint");pchecks++;if(both)f.push(k);if(a.t[jj]!==b.t[jj]&&(a.t[jj]===s||b.t[jj]===s))erased++}fingers.add(f.join(","));
     }pins.push(pin.size);
   }
   let reflectionPairs=0;
   const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
   function rec(chosen){if(chosen.length<blocks.length){for(let a of pairs)rec([...chosen,a]);return}
     const profile=chosen.map(a=>a.join(":")).concat("0:0").join("|"),opp=chosen.map(a=>[0,1,2,3].filter(s=>!a.includes(s)).join(":")).concat("0:0").join("|");
     ck(profile!==opp&&P.get(profile)===P.get(opp),"reflection label");if(profile<opp)reflectionPairs++;
   }rec([]);ck(reflectionPairs===6**blocks.length/2,"count");ck(K.size<=P.size-reflectionPairs,"actual gain");
   const hist={};for(let v of labelProfiles.values())hist[v.size]=(hist[v.size]||0)+1;
   return {blocks,buffer,n,q:String(q),Q:String(Q),U:String(U),delta:str(delta),X:String(X),radiusOverPeriod:Math.sqrt(Number(X)/Number(q*q)),K:K.size,profiles:P.size,fingerprints:fingers.size,reflectionPairs,profileMultiplicityHistogram:hist,pinMin:Math.min(...pins),pinMax:Math.max(...pins),gcd:String(g),targetMass:targets.reduce((a,p)=>a+Math.log(p)/p,0),pchecks,erased,r:rs.map(String),t:ts.map(a=>a.map(String)),components:H.map(a=>a.map(str)),points:A.map(a=>({t:a.t,z:str(a.z)}))};
 }
 return [run([5],[1009,1000009]),run([5,101],[1009,1000009]),run([5,101,1009],[10009,1000009]),run([5,101,1009,10009],[1000033,1000000009])];
}
console.log(JSON.stringify(construction(),null,2));
