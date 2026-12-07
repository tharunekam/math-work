'use strict';
function sourceMap(src) {
 function once(s,a,b){if(s.split(a).length!==2)throw Error('unexpected original source '+a);return s.replace(a,b);}
 const values={...src};let s=values['solver.js'];
 s=once(s,'function solveWords(read,L,words,observed=null) {','function prepare(read,L) {');
 s=once(s,'modelAt=model.open(get,L),features=modelAt.features(words),matrix=physical.build(49,approx),raw=words.map','modelAt=model.open(get,L),matrix=physical.build(49,approx);return function solvePrepared(words,observed=null){const features=modelAt.features(words),raw=words.map');
 s=once(s,"return result;\n}\nfunction fileGraph","return result;\n};}\nfunction solveWords(read,L,words,observed=null){return prepare(read,L)(words,observed);}\nfunction fileGraph");
 s=once(s,'module.exports={solveWords,fileGraph};','module.exports={solveWords,fileGraph,prepare};');values['solver.js']=s;
 let w=values['word-medium.js'];w=once(w,"return {model:M,features:words=>gainFeatures(49,L,words,R.get('energy-costs-capacity').pricesForVariance(49,L),R.get('energy-costs-joint').pricesForVariance(49,L))};","const c=R.get('energy-costs-capacity').pricesForVariance(49,L),j=R.get('energy-costs-joint').pricesForVariance(49,L);return {model:M,features:words=>gainFeatures(49,L,words,c,j)};");
 const memo="s=s.replace('const memo=new Map;function site(L)','const warmStart=new Map;const memo=new Map;function site(L)').replace('function start(L){','function start(L){if(warmStart.has(L))return warmStart.get(L);').replace('return {E,m,q,Q,raw,v,w,price};','const z0={E,m,q,Q,raw,v,w,price};warmStart.set(L,z0);return z0;');";
 w=once(w,'function expose(s){','function expose(s){'+memo);
 values['word-medium.js']=w;
 return values;
}
module.exports={sourceMap};
