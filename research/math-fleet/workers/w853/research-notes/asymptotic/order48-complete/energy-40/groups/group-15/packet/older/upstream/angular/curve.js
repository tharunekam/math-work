"use strict";
function bind(base){
 const eng=base.eng;return {...base,eng:{...eng,assemble(n,A,d){const K=eng.assemble(n,A,d);for(const v of [K.std,K.advanced]){
 const k='medium-primitive-54.js',orig=v[k],hook='pr=!result||result.empty?null:result;';
 if(orig.split(hook).length!==2)throw Error('conditional gain hook');
 let s=orig.replace(hook,hook+'const add65=row.sharp65?require("./primitive-assignment").bounds(row.sharp65,lower,upper):null;');
 for(const h of [0,1]){const t='q(pr.gains['+h+'],1000000)';if(!s.includes(t))throw Error('gain field '+h);
  s=s.replaceAll(t,'max('+t+',add65&&!add65.empty&&le(q(13,20),kappa)?q(add65.gains['+h+'],1000000):'+t+')');}
 v[k]=s;}return K;}}};
}
function solver(s){const h="E.data['primitive-price-'+L+'.json']=price;";if(s.split(h).length!==2)throw Error('price production');
 return s.replace(h,"price={...price,sharp65:E.get('edge-assignment65').table(n,L,priced.gram)};"+h);}
module.exports={bind,solver};