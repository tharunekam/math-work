'use strict';
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function candidatesFive(limit,lo,hi,emit){
 const stats={generated:0,primitiveChain:0,atomPassed:0};
 function accept(v){
  stats.generated++;v.sort((a,b)=>a-b);
  if(v.some((x,i)=>i&&x>4*v[i-1])||v.reduce(gcd)!==1)return;
  stats.primitiveChain++;
  const ways=new Uint8Array(2*v[4]+1),atoms=[];ways[0]=1;
  for(const s of v)if(!ways[s]){
   atoms.push(s);for(let i=s;i<ways.length;i++)ways[i]=Math.min(2,ways[i]+ways[i-s]);
  }
  for(let i=0;i<atoms.length;i++)for(let j=0;j<i;j++){
    const h=atoms[i]+atoms[j];if(ways[h]===1&&!v.includes(h))return;
  }
  stats.atomPassed++;emit(v);
 }
 if(lo<=1&&hi>=1)for(let b=2;b<=Math.min(4,limit);b++)
  for(let c=b+1;c<=Math.min(4*b,limit);c++)for(let d=c+1;d<=Math.min(4*c,limit);d++)
  for(let e=d+1;e<=Math.min(4*d,limit);e++)accept([1,b,c,d,e]);
 for(let a=Math.max(2,lo);a<=hi;a++)for(let b=a+1;a+b<=limit;b++){
  if(b%a===0)continue;
  const ab=a+b,G=new Uint8Array(2*limit+1);G[0]=1;
  for(const s of [a,b])for(let g=s;g<G.length;g++)G[g]|=G[g-s];
  const old=[];for(let x=a+1;x<=limit;x++)if(x!==b&&x!==ab&&G[x])old.push(x);
  for(let i=0;i<old.length;i++)for(let j=0;j<i;j++)accept([a,b,ab,old[j],old[i]]);
  for(let c=b+1;c<=limit;c++){
   if(G[c])continue;
   if(!G[a+c]){if(a+c<=limit)accept([a,b,ab,c,a+c]);continue;}
   for(const d of old)accept([a,b,ab,c,d]);
   const H=G.slice();for(let z=c;z<H.length;z++)H[z]|=H[z-c];
   for(let d=c+1;d<=limit;d++)if(!G[d]&&(H[d]||H[a+d]))accept([a,b,ab,c,d]);
  }
 }
 return stats;
}
function rejectedAt(v){
 const L=4*v[4],bound=(1n<<BigInt(L+1))-1n,inside=[1n],outside=Array(32).fill(0n);
 function semigroup(m){
  if(inside[m]!==undefined)return inside[m];
  const j=31-Math.clz32(m&-m);let z=semigroup(m^(1<<j));
  for(let coin=v[j];coin<=L;coin*=2)z=(z|(z<<BigInt(coin)))&bound;
  return inside[m]=z;
 }
 const all=semigroup(31),limits=v.map(x=>(1n<<BigInt(4*x+1))-1n);
 for(let j=0;j<5;j++)outside[1<<j]=(all<<BigInt(v[j]))&bound;
 for(let m=1;m<31;m++){const bit=m&-m;if(bit!==m)outside[m]=outside[m^bit]|outside[bit];}
 for(let n=1;n<5;n++)for(let m=1;m<31;m++){
  let count=0;for(let s=m;s;s&=s-1)count++;
  if(count===n&&!(semigroup(m)&outside[31^m]&limits[31-Math.clz32(m)]))return n;
 }
 return 0;
}
function structural(lo,hi,limit=256){
 const spectra=[],rejectedStages=Array(5).fill(0);
 const candidateCounts=candidatesFive(limit,lo,hi,v=>{const r=rejectedAt(v);rejectedStages[r]++;if(!r)spectra.push(v);});
 return {lo,hi,limit,candidateCounts,rejectedStages,spectra};
}
if(typeof module!=='undefined')module.exports={gcd,candidatesFive,rejectedAt,structural};
if(typeof module!=='undefined'&&require.main===module){
 const [lo='12',hi='127',limit='256']=process.argv.slice(2);
 console.log(JSON.stringify(structural(+lo,+hi,+limit),null,2));
}
