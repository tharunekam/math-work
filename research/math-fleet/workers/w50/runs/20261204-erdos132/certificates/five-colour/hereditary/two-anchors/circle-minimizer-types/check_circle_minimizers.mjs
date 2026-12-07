// Forward and converse classification of all minimizing subsets on each angular grid.
// A nonempty anchored subset is rotated to contain index zero, so its enclosing
// normalized regular subgroup has vertex indicator sum_{i} 2^(i*T/t).
export function classify(limit=22){
 const data={grids_through:limit,orders_from:10,enumerated:0,minimum:0,models:0,centered:0,uncentered:0,types:{}};
 function card(x){let n=0;while(x){x&=x-1;n++}return n;}
 for(let T=3;T<=limit;T++){
  const mask=2**T-1,models=new Map();
  for(let t=1;t<=T;t++)if(T%t===0){let v=0;for(let x=0;x<T;x+=T/t)v|=1<<x;models.set(t,v);}
  for(let S=1;S<=mask;S+=2){
   const h=card(S);if(h<9)continue;
   const hist=[];
   for(let d=1;2*d<=T;d++){const m=card(S&(((S<<d)&mask)|(S>>>(T-d))));hist[d]=m/(2*d===T?2:1);}
   for(const center of [0,1]){
    const n=h+center;if(n<10)continue;
    let R=0;for(let d=1;2*d<=T;d++){const m=hist[d]+(center&&6*d===T?h:0);if(m>0&&m<=n)R++;}
    if(center&&T%6!==0)R++;data.enumerated++;
    const target=Math.floor(n/2)-(n%6<=1?1:0), achieved=R===target;
    if(R<target)throw Error('below extremum');
    const orders=[];
    if(!center && n%6>=2){orders.push(n);if(n%2===0)orders.push(n+1);}
    if(center){switch(n%6){case 0:orders.push(n);break;case 1:case 2:orders.push(n-1);break;case 4:orders.push(n-1,n+2);break;case 5:orders.push(n+1);break;}}
    const hits=orders.filter(t=>models.has(t)&&(S&~models.get(t))===0);
    if(hits.length>1)throw Error('coincident predicted shapes');
    if(achieved!==(hits.length===1))throw Error('inverse class mismatch at order '+n+' subgroup '+T+' subset '+S);
    if(achieved){data.minimum++;if(center)data.centered++;else data.uncentered++;}
    if(hits.length){data.models++;const key=n%6+':'+center+':'+(hits[0]-h);data.types[key]=(data.types[key]||0)+1;}
   }
  }
 }
 return data;
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_circle_minimizers.mjs'))console.log(JSON.stringify(classify(),null,2));
