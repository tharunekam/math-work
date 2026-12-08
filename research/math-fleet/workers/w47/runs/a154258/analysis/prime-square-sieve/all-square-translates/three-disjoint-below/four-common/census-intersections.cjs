function sharedMenu(hi){
 const H=[2,3,11,27],F=[0,1];while(F.at(-1)<=hi*hi+27)F.push(F.at(-1)+F.at(-2));
 const byDifference=new Map;
 for(let k=0;k<4;k++)for(let j=2;F[j]**2<hi*hi+H[k];j++)for(let i=2;F[i]+F[j]**2<hi*hi+H[k];i++){
   const u=F[i]+F[j]**2,d=u-H[k];if(d%2||!(F[i]%2||F[j]%2))continue;
   const old=byDifference.get(d)||[0,[]];old[0]|=1<<k;old[1].push([k,i,j]);byDifference.set(d,old)
 }
 return [...byDifference].filter(([d,[mask]])=>(mask&(mask-1))!==0).map(([d,[mask,labels]])=>({d,mask,labels})).sort((a,b)=>Math.abs(a.d)-Math.abs(b.d)||a.d-b.d)
}

function census(lo,hi){
 if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<17||hi<lo||hi>2000000)throw Error('bounded root range');
 const table=new Uint8Array(hi+4);table.fill(1,2);
 for(let i=2;i*i<table.length;i++)if(table[i])for(let j=i*i;j<table.length;j+=i)table[j]=0;
 const primes=[];for(let i=2;i<table.length;i++)if(table[i])primes.push(i);
 const candidates=sharedMenu(hi),covered=[],isolated=[];
 function factor(n){for(const p of primes){if(p*p>n)break;if(n%p===0)return p}return 0}
 for(const m of primes){if(m<lo||m>hi)continue;const C=m*m,fail=[];let hit=null;
   for(const q of candidates){const P=C-q.d;if(P<3)continue;
     const square=Math.sqrt(q.d);const d=Number.isInteger(square)&&m-square>1?m-square:factor(P);
     if(!d){hit=[m,q.d];break}if(d<=1||d>=P||P%d!==0)throw Error('invalid square factor');fail.push([q.d,d])
   }
   if(hit)covered.push(hit);else isolated.push({m,all_proper_divisors:fail})
 }
 return {lo,hi,candidates,covered,isolated,total:covered.length+isolated.length}
}
module.exports={sharedMenu,census};
if(require.main===module)console.log(JSON.stringify(census(...process.argv.slice(2).map(Number))));
