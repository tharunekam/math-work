'use strict';

// Interior angles of convex triangles are determined by the opposite length
// and the unordered pair of incident lengths. Use radians throughout.
const {cosineSign}=require('./ordinal-angle-cosines.js');
const {linearAngles}=require('./convex-angle-linear.js');
function angleTest(order, circleLimit = 5, exact = true, cone = null) {
  const edge = Array.from({length: order}, () => []);
  let e = 0;
  for (let i = 0; i < order; i++)
    for (let j = i + 1; j < order; j++)
      edge[i][j] = edge[j][i] = e++;
  function test(domains, knownCircles = []) {
    const lengths = Array.from(domains, d => d && !(d & (d-1)) ? 32-Math.clz32(d) : 0);
    const symbols = new Map(), sums = [], strict = [];
    const angles = new Int16Array(order ** 3).fill(-1);
    const slot = (p,a,b) => (p*order+a)*order+b;
    function at(p,a,b) { return angles[slot(p,a,b)]; }
    function mark(p,a,b,s) { angles[slot(p,a,b)] = angles[slot(p,b,a)] = s; }
    function name(x,y,z) {
      const key = (Math.min(x,y)*9+Math.max(x,y))*9+z;
      if (!symbols.has(key)) symbols.set(key,2*symbols.size);
      return symbols.get(key);
    }
    function sum(a,b,c) {
      sums.push([a,b,c],[a,c^1,b^1],[b,c^1,a^1]);
    }
    for (let i=0; i<order; i++) for (let j=i+1; j<order; j++)
      for (let k=j+1; k<order; k++) {
        const l=lengths[edge[j][k]], m=lengths[edge[i][k]], n=lengths[edge[i][j]];
        if (!(l&&m&&n)) continue;
        const a=name(m,n,l), b=name(l,n,m), c=name(l,m,n);
        mark(i,j,k,a); mark(j,i,k,b); mark(k,i,j,c);
        sum(a,b,c^1);
        const ordered=[[l,a],[m,b],[n,c]].sort((u,v)=>u[0]-v[0]);
        for(let h=0;h<2;h++) if(ordered[h][0]<ordered[h+1][0])
          strict.push([ordered[h][1],ordered[h+1][1]]);
      }
    for (let p=0;p<order;p++) {
      const rr=Array.from({length:order-1},(_,h)=>(p+h+1)%order);
      for (let b=0;b<rr.length;b++) {
        for(const dir of [-1,1]){
          let previous=-1;
          for(let a=b+dir; a>=0&&a<rr.length; a+=dir){
            const u=at(p,rr[b],rr[a]);
            if(u<0) continue;
            if(previous>=0) strict.push([previous,u]);
            previous=u;
          }
        }
        for(let a=0;a<b;a++) for(let c=b+1;c<rr.length;c++){
          const x=at(p,rr[a],rr[b]),y=at(p,rr[b],rr[c]),z=at(p,rr[a],rr[c]);
          if(x>=0 && y>=0 && z>=0) sum(x,y,z);
        }
      }
    }
    const size=2*symbols.size, par=Array.from({length:size},(_,i)=>i);
    function find(a){while(a!==par[a])a=par[a]=par[par[a]];return a;}
    let changed;
    function join(a,b){
      const x=find(a), y=find(b);
      if(x!==y){par[y]=x;changed=true;}
    }
    function equate(a,b){
      join(a,b); join(a^1,b^1);
    }
    const keys=[...symbols.keys()];
    for(let i=0;i<keys.length;i++)for(let j=i;j<keys.length;j++){
      for(const supplement of [false,true]){
        const sign=cosineSign(keys[i],keys[j],supplement);
        if(sign===null)continue;
        const x=2*i,y=2*j+Number(supplement);
        if(sign===0)equate(x,y);
        else if(sign>0)strict.push([x,y]);
        else strict.push([y,x]);
      }
    }
    do {
      changed=false;
      const addition=new Map(), subtraction=new Map();
      function record(tab,key,value) {
        if(tab.has(key))equate(value,tab.get(key));
        else tab.set(key,value);
      }
      for(const [x,y,z] of sums){
        const a=find(x),b=find(y),c=find(z);
        record(addition,Math.min(a,b)*size+Math.max(a,b),c);
        record(subtraction,c*size+a,b);
        record(subtraction,c*size+b,a);
      }
    } while(changed);
    const next=Array.from({length:size},()=>new Set()),degree=new Int32Array(size);
    function lt(x,y){
      const a=find(x),b=find(y);
      if(next[a].has(b))return;
      next[a].add(b);degree[b]++;
    }
    for(const [a,b,c] of sums) strict.push([a,c],[b,c]);
    for(const [a,b] of strict){lt(a,b);lt(b^1,a^1);}
    const stack=[];
    for(let i=0;i<size;i++)if(!degree[i])stack.push(i);
    let seen=0;
    while(stack.length){seen++;const u=stack.pop();for(const v of next[u])if(!--degree[v])stack.push(v);}
    if(seen<size)return 'convex-angle-order';
    let classes=null;
    if(exact && sums.length>=12){
      const linear=linearAngles(symbols.size,sums,strict,find,cone);
      if(linear.rule)return linear.rule;
      classes=linear.classes;
    }
    const circles=[...knownCircles];
    const pop=n=>{let k=0;for(;n;n&=n-1)k++;return k;};
    function circle(mask){
      if(pop(mask)<4)return false;
      for(let i=circles.length-1;i>=0;){
        if(pop(circles[i]&mask)>=3){mask|=circles.splice(i,1)[0];i=circles.length-1;}
        else i--;
      }
      circles.push(mask);return pop(mask)>=circleLimit;
    }
    for(let i=0;i<order;i++)for(let j=i+1;j<order;j++){
      const groups=new Map();
      for(let q=0;q<order;q++)if(q!==i&&q!==j){
        const a=at(q,i,j);if(a<0)continue;
        const label=i<q&&q<j?a^1:a;
        const id=classes?classes[label]:find(label);
        groups.set(id,(groups.get(id)||((1<<i)|(1<<j)))|(1<<q));
      }
      for(const mask of groups.values())if(circle(mask))return 'convex-angle-circle';
    }
    return null;
  }
  return test;
}
module.exports={angleTest};
