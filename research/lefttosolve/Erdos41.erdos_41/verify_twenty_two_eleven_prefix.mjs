function B3Local(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const score=row=>{let a=0,b=1,idx=[];for(let i=0;i<row.length;i++){const d=(i+1)**3;if(row[i]*b>a*d){a=row[i];b=d;idx=[i]}else if(row[i]*b===a*d){idx.push(i)}}const g=gcd(a,b);return {a:a/g,b:b/g,critical:idx};};
 const masks=row=>{let one=0n,two=0n,three=0n;for(const x of row){const s=BigInt(x);one|=1n<<s;two|=one<<s;three|=two<<s;}let twice=0n,once=0n;for(const x of row)twice|=three>>BigInt(x);for(const x of row)once|=twice>>BigInt(x);return{one,two,three,twice,once};};
 const valid=row=>{let nums=new Set();for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){let s=row[i]+row[j]+row[k];if(nums.has(s))return false;nums.add(s)}return true;};
 const options=(row,i,limit)=>{const others=row.filter((_,k)=>k!==i),{once,twice,three}=masks(others);let L=i===0?0:row[i-1]+1,H=Math.min(limit,i===row.length-1?limit:row[i+1]-1);if(L>H)return[];
 const span=H-L+1;let bits=((1n<<BigInt(span))-1n)&~(once>>BigInt(L));let out=[];
 while(bits){const low=bits&-bits,hex=low.toString(16),x=L+(hex.length-1)*4+({1:0,2:1,4:2,8:3}[hex[0]]);bits-=low;const s=BigInt(x);if(!((twice>>(2n*s))&1n)&&!((three>>(3n*s))&1n))out.push(x);}return out;};
 const descent=row=>{let r=[...row],changed=true;while(changed){changed=false;for(let i=0;i<r.length;i++){const v=options(r,i,r[i]-1);if(v.length){r[i]=v[0];changed=true;}}}if(!valid(r))throw Error('collision in descent');return r;};
 return {score,masks,valid,options,descent};
}
function generateNext(row,top){
 const v=B3Local(),m=v.masks(row),a=[];const start=row.at(-1)+1;
 let x=((1n<<BigInt(top+1))-1n)&~(m.once|((1n<<BigInt(start))-1n));
 while(x){const b=x&-x;x-=b;const s=b.toString(16),n=4*(s.length-1)+({1:0,2:1,4:2,8:3}[s[0]]);if(!((m.twice>>BigInt(2*n))&1n))a.push(n);}
 return a;}
function boundedPrice(seed,bestRow,budget,runSeed=0,firstOnly=false){
 const V=B3Local(),goal=bestRow.length,start=V.score(bestRow);let numerator=start.a,denominator=start.b,winner=[...bestRow],wins=0,visits=0,stopped=false,cuts=0;
 let upper=[],upperBits=[];const setBounds=()=>{upper=Array.from({length:goal+1},(_,i)=>Math.floor((numerator*i**3-1)/denominator));upperBits=upper.map(t=>t<0?0n:(1n<<BigInt(t+1))-1n);};setBounds();
 if(seed.some((x,i)=>x>upper[i+1]))return{winner,initial:[start.a,start.b],best:[numerator,denominator],wins,visits,complete:true};
 let random=runSeed>>>0;
 const next=()=>{random=(Math.imul(random,1664525)+1013904223)>>>0;return random;};
 const row=[...seed];let single=0n,pair=0n,triple=0n;for(const x of row){const sh=BigInt(x);single|=1n<<sh;pair|=single<<sh;triple|=pair<<sh;}
 const ix=bit=>{const h=bit.toString(16);return 4*(h.length-1)+({1:0,2:1,4:2,8:3}[h[0]]);};
 function go(a,b,c){
   if(stopped)return;
   if(++visits>budget){stopped=true;return;}
   const depth=row.length,nextRank=depth+1;
   if(depth===goal){
     const v=V.score(row);if(v.a*denominator>=numerator*v.b)return;
     if(!V.valid(row))throw Error('invalid B3 witness');numerator=v.a;denominator=v.b;winner=[...row];wins++;setBounds();if(firstOnly)stopped=true;return;
   }
   const last=row[depth-1],end=upper[nextRank];if(last>=end)return;
   let two=0n,one=0n;for(const x of row)two|=c>>BigInt(x);for(const x of row)one|=two>>BigInt(x);
   let opts=upperBits[nextRank]&~(one|((1n<<BigInt(last+1))-1n));
   if(!opts)return;
   if(depth>=15&&goal-depth>=3){
     let future=upperBits[goal]&~(one|((1n<<BigInt(last+1))-1n)),count=0;
     while(future&&count<goal-depth){const bit=future&-future;future-=bit;const x=ix(bit);if(!((two>>(2n*BigInt(x)))&1n))count++;}
     if(count<goal-depth){cuts++;return;}
   }
   let rest=0n;if(runSeed&&depth<=14){let cut=last+1+next()%(end-last),low=(1n<<BigInt(cut))-1n;rest=opts&low;opts&=~low;}
   for(let pass=0;pass<2&&!stopped;pass++,opts=rest){
     while(opts&&!stopped){const bit=opts&-opts;opts-=bit;const x=ix(bit);if(x>upper[nextRank])break;
       let shift=BigInt(x);if((two>>(2n*shift))&1n)continue;row.push(x);
       const aa=a|bit,bb=b|(aa<<shift);go(aa,bb,c|(bb<<shift));row.pop();
     }
   }
 }
 go(single,pair,triple);return {winner,initial:[start.a,start.b],best:[numerator,denominator],wins,visits,cuts,complete:!stopped};
}
const prefix=[0,6,14,23,47,68,120,252,324,540,725],witness=[0,6,14,23,47,68,120,252,324,540,725,1340,1757,2564,3141,4765,5560,6591,7529,8427,10476,11314];
const children=generateNext(prefix,Math.floor((4765*12**3-1)/4096));
const V=B3Local(),score=V.score(witness);
if(!V.valid(witness)||score.a!==4765||score.b!==4096)throw Error('witness audit');
let total=0;
for(const x of children) {
  const res=boundedPrice([...prefix,x],witness,Number.MAX_SAFE_INTEGER);
  if(!res.complete || res.wins!==0)throw Error('strict traversal');
  total+=res.visits;
}
console.log(JSON.stringify({prefix,witness,children:children.length,total,strictWinners:0}));
