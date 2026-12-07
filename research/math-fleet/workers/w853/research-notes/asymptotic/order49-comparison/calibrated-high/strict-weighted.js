"use strict";
function verify(n,core,read,shelves){
 const k=core.eng.assemble(n,core.A,core.d),base='static'+n+'.js',e=k.runtime({sources:{...k.std,[base]:read(base),'reflection-scale.js':read('reflection-scale.js')},data:k.data});e.get('range-kernels');e.call('static'+n);
 const inputs=e.data['inputs-58-60.json'],nom=e.data['../../arithmetic/natural-normalized-21-169.json'].rows.find(r=>r.order===n);
 const old=e.sources['cutoff-58-block.js'];
 const start=old.indexOf('for(const [cap,lo,gain] of '),end=old.indexOf('){',start);if(start<0||end<start)throw Error('weighted shelves');
 const newLoop='for(const [cap,lo] of '+JSON.stringify(shelves)+'){'+'const geometry=shape.verify(profile,first,cap),mixedPrice=require("./permutation-dual-capacity-58").mixed(first,last,cap,lo,geometry),gain=BigInt(mixedPrice.weightedUnits);if(gain<=0n)throw Error("positive gain");';
 let arr=old.slice(0,start)+newLoop+old.slice(end+2);arr=arr.replace('q(gain,1000)','q(gain,10000000)').replace('throw Error(name);checks.push(name);','throw Error(name+" "+(Number(q(v)[0]*100000000n/q(v)[1])/1e8));checks.push(name);');arr=arr.replace('shelves.push({cap,lo,adjustedLower:', 'shelves.push({cap,lo,gainThousandths:Number(gain/10000n),mixedUnits:mixedPrice.weightedUnits,adjustedLower:');if(!arr.includes('gainThousandths'))throw Error('weighted report binding');arr=arr.replace(/interval:\["\.054","\.126"\]/,'interval:'+JSON.stringify([shelves[0][1]/1000,shelves.at(-1)[0]/1000]));if(shelves.at(-1)[0]!==126||shelves.some((v,i)=>i&&v[1]!==shelves[i-1][0]))throw Error('interval adjacency');
 e.sources['weighted-local-cert.js']=arr;
 const r=e.get('weighted-local-cert').verify(e.data['natural-profile/profile.json'],e.get('interpolation-shape'));
 return {order:n,naturalUpper:nom.normalizedUpper,shapeProfile:inputs.mediumShape,shelves:r,capacity:e.data['high-capacity-58.json'],reflection:e.data['reflection-ladder51.json']};
}
module.exports={verify};