import assert from 'node:assert/strict';

function censusChunk(W,K,n,c){
 const size=1n<<BigInt(n),all=(1n<<size)-1n,patterns=[];
 for(let i=0;i<n;i++){const half=1n<<BigInt(i),ones=(1n<<half)-1n;patterns.push((all/((1n<<(2n*half))-1n))*(ones<<half));}
 let inner=Array(W).fill(0n),column=Array.from({length:W},(_,t)=>t%2===0?all:(t>>1)<n?patterns[t>>1]:((c>>((t>>1)-n))&1)?all:0n);
 const initial=[];
 for(let depth=0;depth<W;depth++){initial.push(column[0]);const next=[];for(let t=0;t+1<column.length;t++)next.push(column[t+1]^(column[t]|inner[t]));inner=column;column=next;}
 let row=initial.concat(Array(Math.max(0,K-W)).fill(0n)),alive=all,prior=all,upper=-1,extremals=[];
 for(let t=0;t<K;t++){
   if(t%2===0){prior=alive;alive&=row[0];if(alive===0n){upper=t;break;}}
   const next=[];for(let i=0;i+1<row.length;i++)next.push(row[i+1]^(row[i]|(i===0?0n:row[i-1])));row=next;
 }
 if(upper<0)throw Error("Window exhausted at "+c);
 if(upper>=100){
   while(prior){const bit=prior&(-prior),lane=bit.toString(2).length-1;let seed=0n;for(let i=0;i<W;i++)if((initial[i]&bit)!==0n)seed+=1n<<BigInt(i);
    let scalar=seed;for(let t=0;t<=upper;t++){if(t%2===0 && Number(scalar&1n)!==Number(t<upper))throw Error("scalar candidate is inconsistent");scalar=(scalar>>1n)^(scalar|(scalar<<1n));}
    extremals.push({lane,seed:"0x"+seed.toString(16)});prior-=bit;}
 }
 return{chunk:c,death:upper,extremals};
}

function scalar(width) {
  let max=0;
  for(let n=0;n<2**width;n++){
    let x=BigInt(n),t=0;
    while(t%2 || (x&1n)){x=(x>>1n)^(x|(2n*x));t++;}
    max=Math.max(max,t);
  }
  return max;
}

const pilot=[];
for(const [W,n] of [[12,4],[16,6]]){
  const groups=Array.from({length:4},(_,c)=>censusChunk(W,65,n,c));
  const exhaust=scalar(W);
  assert.equal(Math.max(...groups.map(x=>x.death)),exhaust);
  pilot.push({W,completeStarts:2**W,max:exhaust});
}

const start=Number(process.argv[2]??0);
const count=Number(process.argv[3]??4096);
assert.ok(Number.isInteger(start)&&Number.isInteger(count)&&start>=0&&count>0&&start+count<=4096);
const groups=Array.from({length:count},(_,i)=>censusChunk(60,135,18,start+i));
const max=Math.max(...groups.map(x=>x.death));
console.log(JSON.stringify({pilots:pilot,start,count,choices:count*2**18,max,groups},null,2));
