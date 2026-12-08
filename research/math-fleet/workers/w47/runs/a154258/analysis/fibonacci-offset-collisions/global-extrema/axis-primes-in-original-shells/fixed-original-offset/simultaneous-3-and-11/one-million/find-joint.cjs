function findJoint(roots) {
 const max=1000000, f=[0,1],cut=max*max+11;while(f.at(-1)<=cut*2)f.push(f.at(-1)+f.at(-2));let axes=new Set;
 for(const powers of [f.slice(2),f.slice(2).map(x=>x*x)])for(let i=1;i<powers.length&&powers[i]-powers[i-1]<=cut;i++)for(let j=i-1;j>=0&&powers[i]-powers[j]<=cut;j--)axes.add(powers[i]-powers[j]);
 const shifts=new Map;for(let t=2;f[t]**2<=cut;t++)for(let s=2;f[s]+f[t]**2<=cut;s++){let v=f[s]+f[t]**2;if(v!==3&&v%2===1&&axes.has(Math.abs(v-3))&&!shifts.has(v))shifts.set(v,[s,t])}
 const vs=[...shifts.keys()].sort((a,b)=>a-b);const sieve=new Uint8Array(1000002),pr=[];for(let i=2;i<sieve.length;i++)if(!sieve[i]){pr.push(i);if(i*i<sieve.length)for(let j=i*i;j<sieve.length;j+=i)sieve[j]=1}
 function factor(n){for(let i=0;i<pr.length;i++){const q=pr[i];if(q*q>n)return 0;if(n%q===0)return q}return 0}
 const joint=[],separate=[],wanted=new Set;let tested=0;for(const m of roots){let neg=[],pos=0;for(const v of vs){let n=m*m+3-v;if(n<3)break;tested++;let q=factor(n);if(q===0){pos=v;wanted.add(n);break}neg.push(q)}if(pos)separate.push([m,pos]);else joint.push([m,neg])}
 return {axis_shifts:vs.map(v=>[v,...shifts.get(v)]),joint,separate,wanted:[...wanted].sort((a,b)=>a-b),tested}
}
module.exports={findJoint};
