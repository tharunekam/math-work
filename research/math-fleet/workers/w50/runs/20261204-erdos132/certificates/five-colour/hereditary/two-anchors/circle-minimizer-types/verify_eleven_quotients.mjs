// Exact quotient sets of normalized seven-element subsets of finite abelian groups.
export function check(groups){
 let examined=0,eleven=0,sixth=0;const detail=[];
 for(const sizes of groups){
  const N=sizes.reduce((a,b)=>a*b,1),coords=Array.from({length:N},(_,x)=>{const out=[];for(const m of sizes){out.push(x%m);x=Math.floor(x/m);}return out;});
  const code=v=>v.reduceRight((s,j,i)=>s*sizes[i]+j,0);
  const sub=coords.map(a=>coords.map(b=>code(a.map((z,i)=>(z-b[i]+sizes[i])%sizes[i]))));
  const divides=(x,k)=>coords[x].every((u,i)=>k*u%sizes[i]===0);
  let local=0,qualified=0;const S=[0],hist=new Int16Array(N);hist[0]=1;
  function rec(start,num){
   if(S.length===7){examined++;local++;if(num!==11)return;eleven++;qualified++;for(let x=0;x<N;x++)if(hist[x]){
    if(!divides(x,11))throw Error('element order does not divide eleven');
    if(divides(x,6)&&!divides(x,3)&&!divides(x,2))sixth++;
   }return;}
   for(let x=start;x<=N-(7-S.length);x++){
    let fresh=0;
    for(const u of S){if(!hist[sub[x][u]]++)fresh++;if(!hist[sub[u][x]]++)fresh++;}
    S.push(x);rec(x+1,num+fresh);S.pop();
    for(const u of S){hist[sub[x][u]]--;hist[sub[u][x]]--;}
   }
  }rec(1,1);detail.push({invariant_factors:sizes,subsets:local,quotients_of_size_11:qualified});
 }
 if(sixth!==0)throw Error('sixth order element');
 return {total_subsets:examined,qualifying:eleven,primitive_six_in_qualifying_quotients:sixth,groups:detail};
}
const groups=[...Array.from({length:18},(_,i)=>[i+7]),[2,4],[3,3],[2,6],[2,2,3],[2,8],[4,4],[2,2,4],[2,2,2,2],[3,6],[2,10],[2,11],[2,12],[2,2,6],[2,3,4]];
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('verify_eleven_quotients.mjs'))console.log(JSON.stringify(check(groups),null,2));
