'use strict';

// A digit machine has start, value(q) and step(q,d) returning [state,weight].
function table(row) {
  return {start:row.start, value:q=>row.terminal[q], step:(q,d)=>row.digits[q][d]};
}
function finite(base,start,key,output,transition) {
  const ids=new Map(), states=[], cache=[];
  function intern(s) {
    const token=key(s);
    if(!ids.has(token)){ids.set(token,states.length);states.push(s);cache.push([]);}
    return ids.get(token);
  }
  return {base,start:intern(start),value:q=>output(states[q]),size:()=>states.length,
    step(q,d){
      if(cache[q][d])return cache[q][d];
      const [next,w]=transition(states[q],d);
      return cache[q][d]=[intern(next),w];
    }};
}
function periodic(base,word) {
  const n=word.length;
  return finite(base,[1%n,0],s=>s.join(','),s=>word[s[1]],([scale,offset],d)=>
    [[(scale*base)%n,(offset+scale*d)%n],1]);
}
function gcd(a,b){
  a=a<0n?-a:a;b=b<0n?-b:b;
  while(b)[a,b]=[b,a%b];
  return a;
}
function add(row,key,value){
  if(!value)return;
  const sum=(row.get(key)||0n)+value;
  if(sum)row.set(key,sum);else row.delete(key);
}
class Span {
  constructor(){this.rows=[];}
  insert(input){
    const row=new Map(input);
    for(const {key,r} of this.rows){
      const s=row.get(key);if(!s)continue;
      const p=r.get(key),g=gcd(p,s),a=p/g,b=s/g;
      for(const [j,v]of row)row.set(j,v*a);
      for(const [j,v]of r)add(row,j,-b*v);
      let c=0n;for(const x of row.values()){c=gcd(c,x);if(c===1n)break;}
      if(c>1n)for(const [j,v]of row)row.set(j,v/c);
    }
    const key=row.keys().next().value;
    if(key===undefined)return false;
    this.rows.push({key,r:row});return true;
  }
}
// Compare the true integer product with a prescribed automatic sequence.
// Product coordinates and their Cartier images are built only when reached.
// Exhausting an explicit budget reports incomplete.
function equalProduct(base,rows,target,limits={}) {
  if(!Number.isSafeInteger(base)||base<2||!rows.length)throw Error('invalid parameters');
  const maxRank=limits.rank||1500,maxTerms=limits.terms||100000,maxCoord=limits.coordinates||200000;
  const coords=[],ids=new Map(), images=new Map(), targetStates=new Set();
  function coord(q,carry) {
    const key=carry+';'+q.join(',');
    if(!ids.has(key)){
      if(coords.length>=maxCoord)throw Error('incomplete: coordinate budget');
      ids.set(key,coords.length);coords.push({q:q.slice(),carry});
    }
    return ids.get(key);
  }
  function terminal(i){
    if(i<0)return BigInt(target.value(-1-i));
    const {q,carry}=coords[i];
    return carry?0n:q.reduce((v,s,k)=>v*BigInt(rows[k].value(s)),1n);
  }
  function image(i,d) {
    if(i<0){
      const [s,w]=target.step(-1-i,d);targetStates.add(s);return [[-1-s,BigInt(w)]];
    }
    const key=i*base+d;
    if(images.has(key))return images.get(key);
    const {q,carry}=coords[i],out=new Map(),next=[];
    function visit(k,degree,sign){
      if(k===rows.length){
        if(degree%base===d)add(out,coord(next,(degree-d)/base),sign);
        return;
      }
      for(let j=0;j<base;j++){
        const [s,w]=rows[k].step(q[k],j);next.push(s);
        visit(k+1,degree+(k+1)*j,sign*BigInt(w));next.pop();
      }
    }
    visit(0,carry,1n);const data=[...out];images.set(key,data);return data;
  }
  function step(row,d){
    const out=new Map();
    for(const [i,w]of row)for(const [j,s]of image(i,d))add(out,j,w*s);
    if(out.size>maxTerms)throw Error('incomplete: sparse-row budget');
    return out;
  }
  const root=new Map([[coord(rows.map(r=>r.start),0),1n],[-1-target.start,-1n]]);
  targetStates.add(target.start);
  const basis=new Span(),work=[{row:root,n:0n,pow:1n}];basis.insert(root);
  let checked=0,maxWidth=1;
  function report(details){return {rank:basis.rows.length,checked,productCoordinates:coords.length,
    targetCoordinates:targetStates.size,maxWidth,...details};}
  function mismatch(row,n){
    let actual=0n,expected=0n;
    for(const [i,c]of row){if(i<0)expected-=c*terminal(i);else actual+=c*terminal(i);}
    return actual===expected?null:report({status:'different',degree:String(n),
      actual:String(actual),target:String(expected)});
  }
  try{
    const init=mismatch(root,0n);if(init)return init;
    for(let i=0;i<work.length;i++){
      const {row,n,pow}=work[i];checked++;
      for(let d=0;d<base;d++){
        const child=step(row,d),index=n+pow*BigInt(d);maxWidth=Math.max(maxWidth,child.size);
        const failure=mismatch(child,index);if(failure)return failure;
        if(!basis.insert(child))continue;
        if(basis.rows.length>maxRank)throw Error('incomplete: rank budget');
        work.push({row:child,n:index,pow:pow*BigInt(base)});
      }
    }
    return report({status:'equal'});
  }catch(e){
    if(!String(e.message).startsWith('incomplete:'))throw e;
    return report({status:'incomplete',reason:e.message});
  }
}
module.exports={table,finite,periodic,equalProduct};
