'use strict';
const word='001210234042052240205012300520302666';
const pins=[[[2],[0]],[[0,1],[0,1]],[[0,1],[0,-1]],[[-1],[1]],[[0,-2],[0]],[[-1],[-1]],[[1,2],[1]],[[1,-1],[-1,-1]],[[-2,-1],[0,1]]];
const lengths=[[4,-4,4],[12],[4,8,4],[16,8,4],[0,0,12],[4,8,16],[12,12,12]];
function check(){
 const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a;};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)));
 const sub=(a,b)=>add(a,b.map(x=>-x)),mul=(a,b)=>{if(!a.length||!b.length)return [];const v=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]+=a[i]*b[j];return trim(v);};
 let k=0;
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const x=sub(pins[i][0],pins[j][0]),y=sub(pins[i][1],pins[j][1]),d=add(mul(x,x),mul(y,y).map(x=>3*x));if(sub(d,lengths[+word[k++]]).length)throw Error('distance identity');}
 const outside=[[[1,2],[-1]],[[1,-1],[1,1]],[[-2,-1],[0,-1]]],eight=lengths.concat([[12,24,12]]);
 const distance=(p,q)=>{const x=sub(p[0],q[0]),y=sub(p[1],q[1]);return add(mul(x,x),mul(y,y).map(v=>3*v));};
 const profiles=outside.map(p=>pins.map(q=>{const d=distance(p,q),r=eight.findIndex(v=>!sub(v,d).length);if(r<0)throw Error('unknown outside spoke');return r;}).join(''));
 for(let i=0;i<outside.length;i++)for(let j=i+1;j<outside.length;j++)if(sub(distance(outside[i],outside[j]),lengths[6]).length)throw Error('outside triangle mismatch');
 return {word,pins,lengths,metric:[1,3],pairs:k,outside,fresh:eight[7],profiles};
}
module.exports={check,word,pins,lengths};
if(require.main===module)console.log(JSON.stringify(check()));
