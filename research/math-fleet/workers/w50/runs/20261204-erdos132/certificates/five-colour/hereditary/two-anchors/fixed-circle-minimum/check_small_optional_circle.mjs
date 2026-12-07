// Rotation-normalized subsets with at most four sites, checked in exact angular arithmetic.
export function smallOrders(limit=32){
  const checked=[0,0,0,0,0],lowest=[0,Infinity,Infinity,Infinity,Infinity],witness=Array(5).fill(null);
  for(let t=3;t<=limit;t++){
    checked[0]++;checked[1]++;lowest[0]=0;lowest[1]=0;
    if(!witness[0])witness[0]={t,indices:[],center:0,histogram:[]};
    if(!witness[1])witness[1]={t,indices:[],center:1,histogram:[]};
    function walk(indices,next) {
      const k=indices.length;
      for(let center=0;center<=1;center++){
        const n=k+center;if(n>4)continue;
        const tally=new Map();
        function add(d,c){tally.set(d,(tally.get(d)||0)+c);}
        for(let i=0;i<k;i++)for(let j=0;j<i;j++){const d=indices[i]-indices[j];add(Math.min(d,t-d),1);}
        if(center&&k>0)add(t%6===0?t/6:'radius',k);
        const rare=[...tally.values()].filter(c=>c>=1&&c<=n).length;
        checked[n]++;if(rare<lowest[n]){lowest[n]=rare;witness[n]={t,indices:indices.slice(),center,histogram:[...tally.values()].sort((a,b)=>a-b)};}
      }
      if(k===4)return;
      for(let i=next;i<t;i++) {indices.push(i);walk(indices,i+1);indices.pop();}
    }
    walk([0],1);
  }
  if(lowest.join(',')!=='0,0,1,1,1')throw Error('small-order mismatch');
  return {angular_grid_limit:limit,anchored_enumerations:checked,lowest,witness};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_small_optional_circle.mjs'))console.log(JSON.stringify(smallOrders(),null,2));
