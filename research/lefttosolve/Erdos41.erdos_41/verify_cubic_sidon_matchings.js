'use strict';

function sample(N,H){
  const low=n=>2*n**3-n*n,high=n=>2*n**3;
  const T=high(N+1)-high(N),a=[],sites=new Set(),pairSums=new Set(),planted=[];
  const inside=d=>T<d&&d<=T+H;
  function permitted(x){
    for(const old of a)if(pairSums.has(x+old)||inside(x-old))return false;
    return true;
  }
  function append(x){
    if(x<low(a.length+1)||x>high(a.length+1))throw Error('rank band');
    for(const old of [...a,x]){if(pairSums.has(old+x))throw Error('Sidon collision');pairSums.add(old+x);}
    a.push(x);sites.add(x);
  }
  function ordinary(i){for(let x=low(i);x<=high(i);x++)if(permitted(x)){append(x);return;}throw Error('ordinary band exhausted');}
  for(let i=1;i<N;i++)ordinary(i);
  for(let j=1;j<=H;j++){
    const i=a.length+1,d=T+j,lo=Math.max(low(i),low(i+1)-d),hi=Math.min(high(i),high(i+1)-d);
    let found=false;
    for(let x=lo;x<=hi;x++)if(permitted(x)&&permitted(x+d)&&!sites.has(x-d)){
      append(x);append(x+d);planted.push([i,i+1,d]);found=true;break;
    }
    if(!found)throw Error('paired band exhausted');
  }
  let observed=[];
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)if(inside(a[j]-a[i]))
    observed.push([i+1,j+1,a[j]-a[i]]);
  if(JSON.stringify(observed)!==JSON.stringify(planted))throw Error('matching isolation');
  const old=[1,12,45,112,225,396,637,960,1377,1900];
  if(!old.every((x,i)=>a[i]===x)||a[3]+a[6]+a[8]!==a[0]+a[4]+a[9])throw Error('early collision');
  return {startRank:N,windowLength:H,offsetOrigin:T,ranks:a.length,unorderedPairSums:pairSums.size,
    range:[a[0],a.at(-1)],maximumRankPriceBelowTwo:a.every((x,i)=>x<=2*(i+1)**3),
    completeDisjointMatching:observed};
}
function verify(){return {command:'node verify_cubic_sidon_matchings.js',samples:[sample(120,4),sample(480,12),sample(900,20)]};}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
