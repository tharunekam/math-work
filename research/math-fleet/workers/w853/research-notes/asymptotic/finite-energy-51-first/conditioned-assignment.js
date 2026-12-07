"use strict";
function setup(sources,modes){const out={...sources};for(const name of ["edge-assignment.js","edge-assignment65.js"]){let s=out[name];
 const f="function table(n,L,g,local=null){",c='require("./edge-gram52").context(n,L,g)',end='module.exports=';
 if(s.split(f).length!==2||s.split(c).length!==2||s.split(end).length!==2)throw Error("conditioned assignment hook");
 s=s.replace(f,"function raw(n,L,g,local,mode){").replace(c,'require("./conditioned-gram").context(n,L,g,mode)');
 const a=s.indexOf(end);out[name]=s.slice(0,a)+"function table(n,L,g,local=null){const results="+JSON.stringify(modes)+".map(mode=>raw(n,L,g,local,mode));const best=results[0];best.values=best.values.map((v,k)=>Math.min(...results.map(x=>x.values[k])));return best;}\n"+s.slice(a);
 }return out;}
module.exports={setup};