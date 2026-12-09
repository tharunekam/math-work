import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function estimateJoint(rules,parent,D,pairEvents=[]){
 const L=52514000,C=278460,g=(a,b)=>b?g(b,a%b):a,lcm=(a,b)=>a/g(a,b)*b,fac=n=>{const z=[];for(let p=2;p*p<=n;p++){if(n%p)continue;let w=1;while(n%p===0){n/=p;w*=p}z.push([p,w])}if(n>1)z.push([n,n]);return z};
 const masks=new Map(Array.from(parent.slice(parent.lastIndexOf('def H2 : Prop :=')).match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s)[0].matchAll(/\((\d+),(\d+)\)/g),m=>[+m[1],BigInt(m[2])]));
 const entry=new Map();function add(p,w){if(!entry.has(p))entry.set(p,{p,W:w,rows:[]});const obj=entry.get(p);obj.W=Math.max(obj.W,w);return obj}
 for(const p of masks.keys())if(L%p!==0)add(p,p);
 let extraScale=1;const left=new Uint8Array(L);left.fill(1);const omitted=[],basePrime=new Map(fac(L));
 for(const rr of rules){const fs=fac(rr.q),d=g(rr.q,L),w=rr.q/d,outside=fs.filter(([p])=>L%p!==0);
   for(const [p,z] of outside)add(p,z);
   let dBase=1;for(const [p,z] of fs)if(L%p===0)dBase*=z;
   extraScale=lcm(extraScale,dBase/g(dBase,L));
   if(w===1){for(let k=rr.residue;k<L;k+=rr.q)left[k]=0;continue}
   if(D%d===0&&g(d,w)===1&&outside.length===1&&outside[0][1]===w){
     entry.get(outside[0][0]).rows.push([d,rr.residue%d,w,rr.residue%w]);
   }else omitted.push({idx:rr.idx,q:rr.q,r:rr.residue,d,extra:dBase/g(dBase,L),outside});
 }
 for(const [id,rr] of pairEvents.entries()){const fs=fac(rr.q),d=g(rr.q,L),outside=fs.filter(([p])=>L%p!==0);let dBase=1;for(const [p,w] of fs)if(L%p===0)dBase*=w;omitted.push({idx:-(id+1),q:rr.q,r:rr.r,d,extra:dBase/g(dBase,L),outside})}
 const qcs=[...masks].filter(([p])=>L%p===0).map(([p,b])=>[p,Array.from({length:p},(_,k)=>Number(b>>BigInt((C*k+1)%p)&1n))]);
 const loc=new Map;for(const e of omitted)if(D%e.d!==0&&!loc.has(e.d))loc.set(e.d,new Map);for(const e of omitted)if(loc.has(e.d)&&!loc.get(e.d).has(e.r%e.d))loc.get(e.d).set(e.r%e.d,new Uint32Array(D));
 const extraLook=[...loc].map(([d,m])=>[d,Array.from({length:d},(_,r)=>m.get(r))]);const base=new Uint32Array(D);
 let baseBefore=0;for(let k=0,j=0;k<L;k++){if(qcs.every(([q,b])=>b[k%q])){baseBefore++;if(left[k]){base[j]++;for(const [d,arr] of extraLook){const hist=arr[k%d];if(hist)hist[j]++}}}if(++j===D)j=0}
 let den=BigInt(baseBefore),totalPer=1;
 const relevant=new Map;for(const e of omitted)for(const [p,w] of e.outside){if(!relevant.has(p))relevant.set(p,new Map);relevant.get(p).set(w+','+(e.r%w),[w,e.r%w])}
 const prod=Array(D).fill(1n),nibble=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4],pop=v=>{let n=0;for(const x of v.toString(16))n+=nibble[parseInt(x,16)];return n};
 for(const e of entry.values()){
   const {p,W,rows}=e;let elig=0n;const mk=masks.get(p);for(let t=0;t<W;t++)if(mk===undefined||(mk>>BigInt((C*(t%p)+1)%p)&1n))elig|=1n<<BigInt(t);den*=BigInt(pop(elig));
   const B=rows.reduce((x,[d])=>lcm(x,d),1);e.B=B;const buckets=new Map;
   for(const [d,r,w,h] of rows){if(!buckets.has(d))buckets.set(d,Array(d).fill(0n));let v=0n;for(let k=h;k<W;k+=w)v|=1n<<BigInt(k);buckets.get(d)[r]|=v}
   const counts=[],cut=new Map;e.restrict=cut;for(const [key,[w,h]] of relevant.get(p)||[]){let v=0n;for(let k=h;k<W;k+=w)v|=1n<<BigInt(k);cut.set(key,{mask:v,counts:[]})}
   for(let j=0;j<B;j++){let bits=elig;for(const [d,m] of buckets)bits&=~m[j%d];counts.push(pop(bits));for(const o of cut.values())o.counts.push(pop(bits&o.mask))}
   e.counts=counts;
   for(let j=0;j<D;j++)prod[j]*=BigInt(counts[j%B]);
 }
 const numerator=base.reduce((a,n,j)=>a+BigInt(n)*prod[j],0n);const correction=[];
 for(const e of omitted){let num=0n;const nonsep=D%e.d!==0;const restricted=nonsep?loc.get(e.d).get(e.r%e.d):base;
   for(let j=nonsep?0:e.r%e.d;j<D;j+=nonsep?1:e.d){const f=restricted[j];if(!f||!prod[j])continue;let aa=1,bb=1;
     for(const [p,w] of e.outside){const t=entry.get(p),h=j%t.B;aa*=t.restrict.get(w+','+(e.r%w)).counts[h];bb*=t.counts[h]}if(aa)num+=BigInt(f)*(prod[j]/BigInt(bb))*BigInt(aa)}
   correction.push({q:e.q,r:e.r,index:e.idx,numerator:String(num*BigInt(extraScale/e.extra))});
 }
 const denominator=den*BigInt(extraScale),upper=numerator*BigInt(extraScale),sum=correction.reduce((a,r)=>a+BigInt(r.numerator),0n);
 return {eligibleDenominator:String(denominator),subsetUncoveredNumerator:String(upper),bonferroniLowerUncoveredNumerator:String(upper-sum),omitted:correction,baseBefore,extraScale,D,currentBank:rules.length,lowerUncoveredMillionths:Number((upper-sum)*1000000000000n/denominator)/1e6,upperUncoveredMillionths:Number(upper*1000000000000n/denominator)/1e6};
}
function buildRules(bank){const gcd=(a,b)=>b?gcd(b,a%b):a;function inv(a,m){let r=m,R=a,x=0,X=1;while(R){const q=Math.floor(r/R);[r,R]=[R,r%R];[x,X]=[X,x-q*X]}return (x%m+m)%m}
  return bank.map(([a,d,f],idx)=>{const m=5*a*d,g=gcd(278460,m),q=m/g;if((1+f)%g)throw Error('Nonexistent progression');const residue=(q-((1+f)/g*inv((278460/g)%q,q))%q)%q;if((1+278460*residue+f)%m)throw Error('Bad inverse');return {idx,q,residue}});
}
function pairLedger(single){const out=[],gcd=(a,b)=>b?gcd(b,a%b):a;function inv(a,m){let r=m,R=a,x=0,X=1;while(R){const q=Math.floor(r/R);[r,R]=[R,r%R];[x,X]=[X,x-q*X]}return (x%m+m)%m}
 for(let i=0;i<single.length;i++)for(let j=0;j<i;j++){const a=single[i],b=single[j],g=gcd(a.q,b.q);if((b.r-a.r)%g)continue;const m=b.q/g,q=a.q*m,r=(a.r+a.q*(m===1?0:(((b.r-a.r)/g*inv(a.q/g%m,m))%m+m)%m))%q;if(r%a.q!==a.r||r%b.q!==b.r)throw Error('Pair CRT error');out.push({q,r,i,j})}return out;
}
function check(rules,parent,cert){const single=estimateJoint(rules,parent,cert.conditioningPeriod),pairs=pairLedger(single.omitted),result=estimateJoint(rules,parent,cert.conditioningPeriod,pairs);
 const summand=result.omitted.filter(o=>o.index>=0).map(o=>BigInt(o.numerator)),tm=result.omitted.filter(o=>o.index<0).map(o=>BigInt(o.numerator)),n=summand.length,pm=Array.from({length:n},()=>Array(n).fill(0n));
 if(n!==149||pairs.length!==7647||tm.length!==pairs.length)throw Error('Unexpected event ledger');for(let h=0;h<pairs.length;h++){const e=pairs[h];pm[e.i][e.j]=pm[e.j][e.i]=tm[h]}
 const D=BigInt(result.eligibleDenominator),A=BigInt(result.subsetUncoveredNumerator);if(D!==BigInt(single.eligibleDenominator)||A!==BigInt(single.subsetUncoveredNumerator))throw Error('Incompatible universes');
 let lower=A-summand.reduce((x,y)=>x+y,0n);const earlier=new Set();for(const [j,disjoint] of cert.lowerWitness){if(earlier.has(j)||!summand[j]||new Set(disjoint).size!==disjoint.length)throw Error('Bad inequality order');for(const i of disjoint){if(!earlier.has(i))throw Error('Witness is later');for(const k of disjoint)if(k!==i&&pm[i][k]!==0n)throw Error('Overlapping witnesses');lower+=pm[i][j]}earlier.add(j)}if(earlier.size!==n)throw Error('Missing event');
 let upper=A;const used=new Set;for(const i of cert.upperWitness){if(used.has(i)||!summand[i])throw Error('Bad second-order witness');upper-=summand[i];for(const j of used)upper+=pm[i][j];used.add(i)}
 const checkFraction=(num,den,[a,b])=>{if(num*BigInt(b)!==den*BigInt(a))throw Error('Fraction mismatch')};checkFraction(lower,D,cert.uncoveredLower);checkFraction(upper,D,cert.uncoveredUpper);checkFraction(D-upper,D,cert.coverageLower);checkFraction(D-lower,D,cert.coverageUpper);
 if(0n>=lower||lower>=upper||upper>=D)throw Error('Invalid bounds');return {families:rules.length,events:n,compatiblePairs:pairs.length,lowerCoveragePercent:100*(1-Number(upper*10n**15n/D)/1e15),upperCoveragePercent:100*(1-Number(lower*10n**15n/D)/1e15)};
}
const [p,b,c]=process.argv.slice(2);const parent=readFileSync(p,'utf8'),bank=JSON.parse(readFileSync(b,'utf8')),cert=JSON.parse(readFileSync(c,'utf8'));const hash=v=>createHash('sha256').update(v).digest('hex');if(hash(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544'||hash(JSON.stringify(bank))!=='c0c9d46f7067c8b40d3e3ebe2f0460f2c4234153ad4788e1c3ff0d96de2a4f58')throw Error('Unrecognized input');console.log(JSON.stringify(check(buildRules(bank),parent,cert)));
