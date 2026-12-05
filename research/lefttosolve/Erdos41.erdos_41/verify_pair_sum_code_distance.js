function pairs(a) {
  const s=new Set();
  for(let i=0;i<a.length;i++) for(let j=i;j<a.length;j++) s.add(a[i]+a[j]);
  return s;
}
function b3(a) {
  const seen=new Set();
  for(let i=0;i<a.length;i++) for(let j=i;j<a.length;j++) for(let k=j;k<a.length;k++) {
    const z=a[i]+a[j]+a[k];if(seen.has(z))return false;seen.add(z);
  }
  return true;
}
function differences(a) {
  const d=new Set();for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)d.add(a[i]-a[j]);
  return d;
}
function misses(a,b) {return [...a].filter(x=>!b.has(x)).length;}
let examples=0,oneVertex=0;
function small(n,upper) {
  const sets=[];
  function rec(a,start) {
    if(a.length===n) {if(b3(a))sets.push([a,pairs(a),differences(a)]);return;}
    for(let i=start;i<=upper;i++)rec([...a,i],i+1);
  }
  rec([],0);
  for(let i=0;i<sets.length;i++)for(let j=0;j<i;j++) {
    const [a,s,da]=sets[i],[b,t,db]=sets[j];
    const k=misses(s,t), m=a.filter(x=>b.includes(x)).length, d=n-m;
    if(misses(da,db)>6*k || k<d*(m-1))throw Error('loss inequality');
    if(d===1){oneVertex++;if(k<n-1)throw Error('one replacement');}
    examples++;
  }
}
small(3,16);small(4,19);
const extremizers=[];
for(const n of [52,53,54,64,96]) {
  const core=Array.from({length:n-1},(_,i)=>7n**BigInt(i));
  const x=7n**BigInt(n+1), y=x-(core[1]-core[0]);
  const a=[...core,x],b=[...core,y],s=pairs(a),t=pairs(b);
  if(!b3(a)||!b3(b)||misses(s,t)!==n-1||misses(t,s)!==n-1)throw Error('extremizer');
  extremizers.push([n,2*(n-1)]);
}
function candidateCheck(a,bad,s) {
  const seen=new Set([...s].filter(x=>!bad.has(x)));
  for(const x of a) {
    if(seen.has(2*x))continue;
    const neighbors=a.filter(y=>y!==x && seen.has(x+y));
    if(!neighbors.some((y,i)=>neighbors.slice(i+1).some(z=>seen.has(y+z))))throw Error('triangle');
  }
}
const toy=[1,5,25,125,625],toyS=pairs(toy),items=[...toyS];let masks=0;
for(let i=0;i<items.length;i++)for(let j=i+1;j<items.length;j++)for(let k=j+1;k<items.length;k++){
  candidateCheck(toy,new Set([items[i],items[j],items[k]]),toyS);masks++;
}

console.log({examples,oneVertex,extremizers,masks});
