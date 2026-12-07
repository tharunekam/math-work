'use strict';
function searchTwoFree(cap,horizon,free,first,stop) {
 if(!Number.isInteger(free)||free<2||free>9)throw Error('free weight');
 const patterns=[];for(let d=1;d<=cap;d++)for(let bits=0;bits<2**(d-1);bits++){const w=[1,...Array.from({length:d-1},(_,i)=>(bits>>i&1)?-1:1)];if(!patterns.some(s=>Array.from({length:d*s.length},(_,i)=>w[i%d]===s[i%s.length]).every(Boolean)))patterns.push(w)}
 const anchor=free===2?3:2, M=patterns.length;if(!Number.isSafeInteger(M**6)||!(first>=0&&first<stop&&stop<=M))throw Error('catalog scope');
 const nodes=[];function node(sample){nodes.push({sample,count:0,child:[-1,-1]});return nodes.length-1}
 function root(codes){const id=node(codes[0]);for(const k of codes){const w=patterns[k];let p=id;nodes[p].count++;for(let j=1;2*j<=horizon;j++){const s=+(w[j%w.length]===1);if(nodes[p].child[s]<0)nodes[p].child[s]=node(k);p=nodes[p].child[s];nodes[p].count++}}return id}
 let all=root(patterns.map((_,i)=>i)),active=Array(10).fill(all);
 const a=Array.from({length:10},()=>new Int8Array(horizon+1)),g=Array.from({length:10},()=>new Int32Array(horizon+1));for(let k=1;k<=9;k++)a[k][0]=g[k][0]=1;
 const bound=Array(horizon+1).fill(0);bound[0]=1;for(let k=1;k<=9;k++)for(let n=k;n<=horizon;n++)bound[n]+=bound[n-k];if(Math.max(...bound)>2**30)throw Error('coefficient bound');let high=0,states=0,best=null;const successes=Array(horizon+1).fill(0);const jobs=Array.from({length:horizon+1},(_,n)=>[2,3,4,5,6,7,8,9].filter(k=>n%k===0));
 function step(n,count){if(n>horizon)return;states++;const base=new Int32Array(10);for(let k=2;k<=9;k++){let z=base[k-1];for(let j=1;j*k<n;j++)z+=a[k][j]*g[k-1][n-j*k];base[k]=z}let fixed=base[9];for(let j=1;j<n;j++)fixed+=a[1][j]*g[9][n-j];const ws=jobs[n];
 function choose(pos,add,mass){if(Math.abs(fixed+add)>ws.length-pos+2)return;if(pos<ws.length){let k=ws[pos];if(k===free){for(const t of [-1,1]){a[k][n/k]=t;choose(pos+1,add+t,mass)}return}let p=active[k],v=nodes[p];for(let b=0;b<=1;b++){let next=v.child[b];if(next<0)continue;active[k]=next;const t=2*b-1;a[k][n/k]=t;let mult=mass/v.count*nodes[next].count;if(!Number.isSafeInteger(mult))throw Error('weight');choose(pos+1,add+t,mult)}active[k]=p;return}
 let v=0;for(let k=2;k<=9;k++){if(n%k===0)v+=a[k][n/k];g[k][n]=base[k]+v}for(const t of [-1,1]){if(Math.abs(t+fixed+add)>1)continue;a[1][n]=t;successes[n]+=mass;if(!Number.isSafeInteger(successes[n]))throw Error('prefix count');if(n>high){high=n;best={rows:Array.from({length:9},(_,k)=>Array.from(a[k+1].slice(1,Math.floor(n/(k+1))+1),v=>v===1?'+':'-').join('')),higherPeriods:Array.from({length:8},(_,i)=>free===i+2?null:patterns[nodes[active[i+2]].sample])}}step(n+1,mass)}
 }choose(0,0,count)}
 for(let code=first;code<stop;code++){active[anchor]=root([code]);successes[0]+=M**6;step(1,M**6)}
 return {cap,horizon,free,anchor,first,stop,patterns:patterns.length,higherSpecifications:successes[0],high,states,successes:successes.slice(0,high+2),best}
}
module.exports={searchTwoFree};
if(require.main===module) console.log(JSON.stringify(searchTwoFree(...process.argv.slice(2).map(Number)),null,2));
