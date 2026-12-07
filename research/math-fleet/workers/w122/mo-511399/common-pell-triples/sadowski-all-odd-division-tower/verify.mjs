import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const c=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));
function verifyNonpowers(baseFactors,limit=510000){
 const prime=new Uint8Array(limit+1).fill(1);prime[0]=prime[1]=0;
 for(let p=2;p*p<=limit;p++)if(prime[p])for(let k=p*p;k<=limit;k+=p)prime[k]=0;
 const L=[];for(let l=3;l<2000;l+=2)if(prime[l])L.push(l);
 const missing=L.map(l=>new Set(baseFactors.map((_,i)=>i)));const rows=[];
 let blocks=0;
 for(let p=7;p<=limit;p++)if(prime[p]&&p!==11&&p!==43){
   const targets=L.map((l,j)=>(p-1)%l===0&&missing[j].size?j:-1).filter(j=>j!==-1);if(!targets.length)continue;
   const mod=n=>((n%p)+p)%p;
   function pow(x,n){let r=1;for(x=mod(x);n;n=Math.floor(n/2)){if(n%2)r=r*x%p;x=x*x%p;}return r}
   if(pow(33,(p-1)/2)!==1)continue;
   function sqrt(x){x=mod(x);if(!x)return 0;if(pow(x,(p-1)/2)!==1)return null;if(p%4===3)return pow(x,(p+1)/4);
     let s=0,d=p-1;while(d%2===0){s++;d/=2}let z=2;while(pow(z,(p-1)/2)!==p-1)z++;let c=pow(z,d),t=pow(x,d),v=pow(x,(d+1)/2);
     while(t!==1){let i=1,a=t*t%p;while(a!==1){a=a*a%p;i++}let b=pow(c,2**(s-i-1));v=v*b%p;c=b*b%p;t=t*c%p;s=i}return v}
   const rt=sqrt(33),s=247*pow(43,p-2)%p;
   if(mod(s-rt)===0||mod(s+rt)===0)continue;
   const ratio=mod(s+rt)*pow(s-rt,p-2)%p;
   const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a};
   const rem=(a,b)=>{a=a.slice();const inv=pow(b.at(-1),p-2);while(a.length>=b.length){let k=a.length-b.length,t=a.at(-1)*inv%p;for(let i=0;i<b.length;i++)a[k+i]=mod(a[k+i]-t*b[i]);trim(a)}return a};
   const mon=a=>a.length?a.map(x=>x*pow(a.at(-1),p-2)%p):[];
   const gcd=(a,b)=>{while(b.length){let r=rem(a,b);a=b;b=r}return mon(a)};
   const mul=(a,b)=>{if(!a.length||!b.length)return[];let r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=(r[i+j]+a[i]*b[j])%p;return r};
   const pp=(a,n,f)=>{let r=[1];for(;n;n=Math.floor(n/2)){if(n%2)r=rem(mul(r,a),f);a=rem(mul(a,a),f)}return r};
   function roots(f){f=trim(f.map(mod));if(f.length<2)return[];if(f.length===2)return [mod(-f[0])*pow(f[1],p-2)%p];if(f.length===3){let t=sqrt(f[1]*f[1]-4*f[0]*f[2]);if(t===null)return[];let inv=pow(2*f[2],p-2);return [...new Set([mod(-f[1]+t)*inv%p,mod(-f[1]-t)*inv%p])]}
     const z=pp([0,1],p,f);while(z.length<2)z.push(0);z[1]=mod(z[1]-1);const h=gcd(f,trim(z));
     if(h.length<f.length)return roots(h);
     for(let a=1;a<p;a++){const z=pp([a,1],(p-1)/2,h);if(!z.length)continue;z[0]=mod(z[0]-1);let d=gcd(h,trim(z));if(d.length<2||d.length>=h.length)continue;
       let h2=h.slice(),e=Array(h.length-d.length+1).fill(0);while(h2.length>=d.length){let k=h2.length-d.length;e[k]=h2.at(-1);for(let i=0;i<d.length;i++)h2[k+i]=mod(h2[k+i]-e[k]*d[i]);trim(h2)}return [...roots(d),...roots(e)]}
     throw Error('finite field factorization stalled')}
   for(const i of new Set(targets.flatMap(j=>[...missing[j]]))){
     for(const z of baseFactors[i]===null?[null]:roots(baseFactors[i])){if(z!==null&&(!mod(baseFactors[i].at(-1))||!mod(baseFactors[i].slice(1).map((a,j)=>a*(j+1)).reduceRight((r,a)=>mod(r*z+a),0))))continue;if(z!==null&&(mod(z+rt)===0||mod(z-rt)===0))continue;let delta=z===null?ratio:mod(z-rt)*pow(z+rt,p-2)%p*ratio%p;
       for(const j of targets)if(missing[j].has(i)&&pow(delta,(p-1)/L[j])!==1){missing[j].delete(i);rows.push([i,L[j],p,z,rt])}}
   }
   if(missing.reduce((k,s)=>k+s.size,0)===1)break;blocks++;
 }
 return {rows,unresolved:missing.flatMap((s,j)=>[...s].map(i=>[i,L[j]])),maxPrime:Math.max(...rows.map(v=>v[2])),primes:L.length,blocks}
}
function replay(baseFactors,rows){let seen=new Set;function pow(a,n,p){let r=1n;for(a=(a%p+p)%p;n;n>>=1n){if(n&1n)r=r*a%p;a=a*a%p}return r};for(const r of rows){let [i,ell,pp,x,t]=r,key=i+'/'+ell,p=BigInt(pp),z=x===null?0n:BigInt(x),rt=BigInt(t);if(seen.has(key))throw Error('duplicate');seen.add(key);for(let u=2;u*u<=pp;u++)if(pp%u===0)throw Error('composite witness');let b=0n;for(const f of (baseFactors[i]??[]).slice().reverse())b=(z*b+BigInt(f))%p;let df=0n;if(x!==null){if(BigInt(baseFactors[i].at(-1))%p===0n)throw Error('degree');for(const c of baseFactors[i].slice(1).map((a,j)=>a*(j+1)).reverse())df=(z*df+BigInt(c))%p;if(!df)throw Error('multiple root')}if(b||((rt*rt-33n)%p)||pp%ell!==1)throw Error('field mismatch');if((x===null)!==(baseFactors[i]===null))throw Error("infinity");let A=(x===null?1n:z-rt)*(247n+43n*rt),B=(x===null?1n:z+rt)*(247n-43n*rt);if(A%p===0n||B%p===0n||pow(A,(p-1n)/BigInt(ell),p)===pow(B,(p-1n)/BigInt(ell),p))throw Error('unproved nonpower')}return seen.size}
function specializationChecks(){
 const A=2654n,B=247n,vals={A,B,M4:A-4n*B,P2:A+2n*B,F:A**4n+76n*A*A*B*B+64n*B**4n,G:5n*A*A-2n*A*B-40n*B*B,H:A*A-4n*A*B-8n*B*B,M6:A-6n*B,L4:3n*A+4n*B};
 const ds={A:1,B:1,M4:1,P2:1,F:4,G:2,H:2,M6:1,L4:1};
 const legs=[['M4','P2','F','A','B','G'],['M4','P2','F','H','M6','L4'],['A','B','G','H','M6','L4']];
 const out=[];
 for(const mod4 of [1,3])for(const five of [false,true])for(const eleven of [false,true])for(const twisted of [false,true]){
   const v={...vals,sign:-1n,two:2n,three:3n,V:-33n,eleven:11n};if(mod4===3)for(const k of Object.keys(ds))if(ds[k]%2)v[k]*=33n;
   v.first=5n*(mod4===3?33n:1n);
   for(let j=0;j<3;j++){let keys=['sign','two','three',...legs[j]];
      if(!twisted||j)keys.push('V');if(five&&keys.includes('L4'))keys.push('first');if(eleven&&keys.includes('A'))keys.push('eleven');
      let kernel=Array.from({length:2**keys.length-1},(_,i)=>i+1),witness=[];
      for(let p=5;p<1500&&kernel.length;p+=2){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(k=>p%k===0))continue;
        let u=keys.map(k=>Number((v[k]%BigInt(p)+BigInt(p))%BigInt(p)));if(u.includes(0))continue;
        let squares=new Set(Array.from({length:p},(_,k)=>k*k%p)),row=u.reduce((r,x,k)=>r+(squares.has(x)?0:2**k),0);
        const old=kernel.length;kernel=kernel.filter(x=>{let a=x&row,par=0;while(a){par^=1;a&=a-1}return !par});if(kernel.length!==old)witness.push(p)}
      const actual=kernel.map(mask=>keys.filter((_,k)=>mask>>k&1).sort().join('*'));
      const want=eleven&&keys.includes('A')&&keys.includes('V')?['V*eleven*sign*three']:[];
      if(String(actual)!==String(want))throw Error(JSON.stringify({mod4,five,eleven,twisted,j,keys,actual,want}));
      out.push({mod4,five,eleven,twisted,j,rank:witness.length,kernel:actual,witness});}
 }
 return out;
}
const r=verifyNonpowers(c.zFactors);
assert.deepEqual(r.unresolved,[[8,5]]);assert.equal(r.rows.length,2717);assert.equal(r.maxPrime,c.maxPrime);assert.equal(r.primes,302);assert.equal(replay(c.zFactors,r.rows),2717);assert.deepEqual(specializationChecks(),c.matrices);
const prev=JSON.parse(readFileSync(new URL('../sadowski-cubic-pell-covers/certificate.json',import.meta.url),'utf8')).find(z=>z.seed.join('/')==='247/43');assert.deepEqual(prev.main.rank,c.main);assert.deepEqual(prev.twist.rank,c.twist);assert.equal(c.main.rank,3);assert.equal(c.twist.rank,0);
let j=1n,k=0n;for(let i=0;i<5;i++)[j,k]=[-5n*j+33n*k,j-5n*k];assert.equal(j,-71600n);assert.equal(k,12464n);assert.equal(3n*(247n*j+33n*43n*k),-19n*(247n*k+43n*j));
console.log(JSON.stringify({oddPrimeWitnesses:r.rows.length,maximumWitnessPrime:r.maxPrime,specializationMatrices:c.matrices.length,fiberRanks:[c.main.rank,c.twist.rank]}));
