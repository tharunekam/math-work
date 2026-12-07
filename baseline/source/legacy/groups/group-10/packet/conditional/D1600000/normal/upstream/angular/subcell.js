'use strict';function bind(source,depth=3){
 if(!Number.isSafeInteger(depth)||depth<0||depth>8)throw Error('subdivision depth');const h='if(l<h)cells.push(cell(l,h,Math.max(v.raw[j],fine[0].raw[k]),Math.max(w.raw[j],fine[1].raw[k])));';
 const impl='if(l<h){const rawPrice=Math.max(v.raw[j],fine[0].raw[k]),jointPrice=Math.max(w.raw[j],fine[1].raw[k]);function split(x,y,depth){const out=cell(x,y,rawPrice,jointPrice);if(out[4]||depth===0||y-x<2){cells.push(out);return;}const mid=Math.floor((x+y)/2);split(x,mid,depth-1);split(mid,y,depth-1);}split(l,h,'+depth+');}';
 if(source.split(h).length!==2)throw Error('missing original single-cell evaluation');return source.replace(h,impl);
}module.exports={bind};