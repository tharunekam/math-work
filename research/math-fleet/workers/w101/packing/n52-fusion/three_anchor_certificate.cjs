"use strict";
// Derive a certificate from continuous rectangle bounds at a free grid corner.
// Each branch is one placement of an unused tile covering the chosen cell.
function certificate(side,labels,fixed) {
  function separate(a,b){return a.x+a.width<=b.x||b.x+b.width<=a.x||a.y+a.height<=b.y||b.y+b.height<=a.y;}
  function contains(p,x,y){return p.x<=x&&x<p.x+p.width&&p.y<=y&&y<p.y+p.height;}
  function visit(placed,free){
    function blocked(x,y){return x<0||y<0||x>=side||y>=side||placed.some(p=>contains(p,x,y));}
    function lines(horiz){
      const values=new Set([0,side-1]);
      for(const p of placed){
        const o=horiz?p.x:p.y,t=o+(horiz?p.width:p.height);
        for(const a of [o-1,o,t-1,t])if(a>=0&&a<side)values.add(a);
      }
      return [...values].sort((a,b)=>a-b);
    }
    let best;
    for(const [x,y] of [[149,46],[147,46],[148,47],...lines(true).flatMap(x=>lines(false).map(y=>[x,y]))]){
      if(blocked(x,y))continue;
      for(const dx of [-1,1])for(const dy of [-1,1]){
        if(!blocked(x+dx,y)||!blocked(x,y+dy))continue;
        const options=[];
        for(const k of free)for(let rot=0;rot<=1;rot++){
          const width=k+rot,height=k+1-rot;
          const p={k,x:dx<0?x:x-width+1,y:dy<0?y:y-height+1,width,height};
          if(p.x>=0&&p.y>=0&&p.x+width<=side&&p.y+height<=side&&placed.every(q=>separate(p,q)))options.push(p);
        }
        if(!best||options.length<best.options.length)best={x,y,dx,dy,options};
        if(!options.length)return {x,y,dx,dy,branches:[]};
        if((placed.length===fixed.length && x===149 && y===46)||(placed.length===fixed.length+1 && x===147 && y===46))return {x,y,dx,dy,branches:options.map(p=>({place:p,next:visit([...placed,p],free.filter(k=>k!==p.k))}))};
      }
    }
    if(!best)throw Error("Arrangement contains no corner constraint");
    const {x,y,dx,dy,options}=best;
    return {x,y,dx,dy,branches:options.map(p=>({place:p,next:visit([...placed,p],free.filter(k=>k!==p.k))}))};
  }
  return visit(fixed,labels.filter(k=>fixed.every(p=>p.k!==k)));
}
module.exports={certificate};
