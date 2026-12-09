'use strict';

// Every endpoint set is strictly convex, so three of its members determine
// one circle. Explicitly centered circles give edge constraints as well.
function centeredCircles(order) {
  const edges=Array.from({length:order},()=>[]);
  let b=0;
  for(let i=0;i<order;i++)for(let j=i+1;j<order;j++)edges[i][j]=edges[j][i]=b++;
  const pop=mask=>{let n=0;for(;mask;mask&=mask-1)n++;return n;};
  return function inspect(domains,previous){
    const circles=[...previous], centers=[];
    let changed=false;
    function merge(mask){
      for(let i=circles.length-1;i>=0;){
        if(pop(circles[i]&mask)>=3){mask|=circles.splice(i,1)[0];i=circles.length-1;}
        else i--;
      }
      circles.push(mask);return pop(mask)>=5;
    }
    for(let i=0;i<order;i++){
      const groups=new Map();
      for(let j=0;j<order;j++)if(i!==j){
        const mask=domains[edges[i][j]];
        if(mask && !(mask&(mask-1)))groups.set(mask,(groups.get(mask)||0)|(1<<j));
      }
      for(const [hue,sites] of groups)if(pop(sites)>=3){
        if(merge(sites))return {rule:'five-on-centered-circle'};
        centers.push({i,hue,sites});
      }
    }
    for(let j=0;j<centers.length;j++){
      const {i,hue,sites}=centers[j];
      for(const other of centers.slice(0,j))
        if(other.i!==i && pop(other.sites&sites)>=3)return {rule:'two-circle-centers'};
      const circle=circles.find(c=>(c&sites)===sites);
      if(circle&(1<<i))return {rule:'center-on-own-circle'};
      for(let q=0;q<order;q++)if(circle&(1<<q)){
        const e=edges[i][q];if(!(domains[e]&hue))return {rule:'circle-spoke-rank'};
        if(domains[e]!==hue){domains[e]=hue;changed=true;}
      } else if(q!==i && pop(circle)===4){
        const e=edges[i][q];
        if(domains[e]&hue){
          domains[e]&=~hue;changed=true;
          if(!domains[e])return {rule:'circle-spoke-rank'};
        }
      }
      if(pop(circle)===4){
        let palette=hue;
        for(let a=0;a<order;a++)if(circle&(1<<a))for(let q=0;q<a;q++)
          if(circle&(1<<q))palette|=domains[edges[a][q]];
        if(pop(palette)<=3)return {rule:'physical-three-color-centered-frame'};
      }
    }
    return {circles,changed};
  };
}
module.exports={centeredCircles};
