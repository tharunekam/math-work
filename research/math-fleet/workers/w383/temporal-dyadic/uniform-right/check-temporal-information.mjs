import { readFileSync } from 'node:fs';
function eastAutomaton(width,limit=10000){
 const n=2**width,mask=n-1,all=(1n<<BigInt(n))-1n;
 const target=Array.from({length:3},()=>Array(n).fill(0n));
 for(let s=0;s<n;s++)for(let q=0;q<3;q++){
   const b=Number(q===2);
   if(q<2&&(s&1)!==q)continue;
   for(let r=0;r<2;r++){const next=(((s<<1)|b)^(s|((s>>>1)|(r<<(width-1)))))&mask;target[q][s]|=1n<<BigInt(next);}
 }
 const sets=[all],id=new Map([[all,0]]),edges=[];
 for(let i=0;i<sets.length;i++){
   const row=[];for(let q=0;q<3;q++){
     let t=0n;for(let s=0;s<n;s++)if((sets[i]>>BigInt(s))&1n)t|=target[q][s];
     if(t && !id.has(t)){if(sets.length>=limit)throw Error("subset limit "+limit);id.set(t,sets.length);sets.push(t);}
     row.push(t?id.get(t):-1);
   }edges.push(row);
 }
 return {width,states:sets.map(s=>s.toString(16)),edges};
}

const c=JSON.parse(readFileSync(new URL('./information-vector.json',import.meta.url),'utf8'));
const g=eastAutomaton(6),v=c.weights.map(BigInt);
if(v.length!==4594||g.edges.length!==v.length||v.some(x=>x<=0n))throw Error('invalid vector');
let min=null;
for(const [i,[a,b,d]]of g.edges.entries()){
 const white=(v[a]||0n)+(v[b]||0n),black=v[d]||0n;
 const slack=1276943n*v[i]-1000000n*(white>black?white:black);
 if(slack<0n)throw Error('failed state '+i);
 if(min===null||slack<min)min=slack;
}
const num=1276943n**25n*25n**25n,den=2000000n**25n*4n**4n*21n**21n;
if(num>=den)throw Error('Hamming rate');
console.log(JSON.stringify({states:v.length,minimumSlack:min.toString(),initial:v[0].toString(),minimum:v.reduce((a,b)=>a<b?a:b).toString(),errorFraction:'4/25',powerRatioUpperPPB:Number((num*1000000000n+den-1n)/den)},null,2));
