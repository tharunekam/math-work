'use strict';

function starOrders(center,neighbors,known){
 const n=neighbors.length,orders=[];
 function sign(a,b,c){const odd=((a>b)+(a>c)+(b>c))&1;const v=[a,b,c].sort((i,j)=>i-j);
  const code=361*v[0]+19*v[1]+v[2];if(!known.has(code))return 0;return (known.get(code)^odd)?-1:1;}
 function visit(order,left){
  if(!left.length){orders.push(order);return;}
  for(let i=0;i<left.length;i++){const z=left[i];if(order.some(a=>sign(center,a,z)<0))continue;
   if(order.some((a,j)=>order.slice(j+1).some(b=>sign(a,b,z)<0)))continue;
   visit(order.concat(z),left.slice(0,i).concat(left.slice(i+1)));}
 }
 visit([],neighbors);
 return orders;
}
function make(n,L,known){
 const id=Array.from({length:n},()=>[]),nbr=Array.from({length:n},()=>[]);let edges=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=edges++;
 for(const [a,b]of L){nbr[a].push(b);nbr[b].push(a);}
 const stars=[];
 for(let a=0;a<n;a++)if(nbr[a].length>=3){
  const V=nbr[a],es=[];for(let j=0;j<V.length;j++)for(let k=j+1;k<V.length;k++)es.push(id[V[j]][V[k]]);
  const maps=new Map();
  for(const ord of starOrders(a,V,known)){
   const inequalities=[];
   for(let j=0;j<ord.length;j++)for(let k=j+2;k<ord.length;k++){
    const e=es.indexOf(id[ord[j]][ord[k]]);inequalities.push([es.indexOf(id[ord[j+1]][ord[k]]),e],[es.indexOf(id[ord[j]][ord[k-1]]),e]);}
   const key=inequalities.map(([x,y])=>x+':'+y).sort().join(' ');
   if(!maps.has(key))maps.set(key,inequalities);
  }
  stars.push({a,es,orders:[...maps.values()]});
 }
 function propagate(dom){let changed=false;
  for(const {es,orders}of stars){const sum=es.map(()=>0);
   for(const opts of orders){const d=es.map(e=>dom[e]);let bad=false,again;
    do{again=false;for(const [i,j]of opts){const u=d[i],v=d[j],x=u&((1<<(31-Math.clz32(v)))-1),y=v&~(2*(u&-u)-1);
     if(!x||!y){bad=true;break;}if(x!==u||y!==v)again=true;d[i]=x;d[j]=y;}}while(again&&!bad);
    if(!bad)for(let j=0;j<es.length;j++)sum[j]|=d[j];}
   for(let j=0;j<es.length;j++){if(!sum[j])return {ok:false,rule:'acute-spoke-order'};if(dom[es[j]]!==sum[j]){dom[es[j]]=sum[j];changed=true;}}
  }
  return {ok:true,changed};
 }
 return {propagate,orders:stars.map(s=>[s.a,s.orders.length])};
}
module.exports={starOrders,make};
