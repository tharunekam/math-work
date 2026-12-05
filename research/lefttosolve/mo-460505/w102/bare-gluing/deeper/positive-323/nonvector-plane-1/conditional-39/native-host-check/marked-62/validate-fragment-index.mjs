import {translatedFragmentScreen} from './translated-fragment-screen.mjs';
function verifyFragmentIndex(make) {
  const N=2187,add=(a,b)=>{
    let z=0,p=1;
    while(a||b){z+=p*((a%3+b%3)%3);a=Math.floor(a/3);b=Math.floor(b/3);p*=3;}
    return z;
  };
  const neg=a=>add(a,a),minus=(a,b)=>add(a,neg(b)),axis=(a,b)=>Math.min(minus(a,b),minus(b,a));
  let seed=92951;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  const fragments=[[0,1,2,3,4,5],[0,4,23,57,115,160],[0,8,19,22,81],[0,52,190,253,911]];
  const finder=make(fragments.map(f=>[f.slice(0,3),f,null]));
  const compare=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const totals={tested:0,terminal:0,with_positive:0,with_signed:0};
  for(let trial=0;trial<120;trial++){
    const fs=fragments[trial%fragments.length],shift=rnd(N),sf=fs.map(x=>add(x,shift));
    const points=sf.slice(0,2+trial%4);
    for(let j=0;j<8;j++){const x=rnd(N);if(!points.includes(x))points.push(x);}
    const inside=new Uint8Array(N),allowed=new Uint8Array(N).fill(1);
    for(const x of points)inside[x]=1;
    for(const x of sf)if(!inside[x]&&trial%3===0)allowed[x]=0;
    const legal=(d,t)=>trial%5!==0 && (d+3*t+trial)%7!==0;
    const frame={points,inside,allowed,axis,plus:add,minus,legal},direct=finder(frame);
    let falseCase=false;const forced=new Set(),sig=new Map();
    for(const f of fragments)for(let z=0;z<N;z++){
      const translated=f.map(x=>add(x,z)),joint=translated.filter(x=>inside[x]),more=translated.filter(x=>!inside[x]);
      if(joint.length<3||!more.length)continue;
      const a=axis(joint[0],joint[1]),t=add(joint[0],add(joint[1],joint[2]));
      const equal=joint.length>3||!legal(a,t),cannot=more.some(x=>!allowed[x])||points.length+more.length>27;
      if(equal&&cannot)falseCase=true;
      else if(equal){for(const x of more)forced.add(x);}
      else if(cannot){if(sig.has(a)&&sig.get(a)!==t)falseCase=true;sig.set(a,t);}
    }
    if(!!direct.terminal!==falseCase)throw Error('Different terminal at '+trial);
    if(falseCase)totals.terminal++;
    else {
      const expected=[...sig].sort((a,b)=>a[0]-b[0]),got=direct.restrictions.map(([d,[v]])=>[d,v]).sort((a,b)=>a[0]-b[0]);
      if(!compare(expected,got)||!compare([...forced].sort((a,b)=>a-b),direct.mandatory.slice().sort((a,b)=>a-b)))throw Error('Different consequences at '+trial);
      if(forced.size)totals.with_positive++;
      if(sig.size)totals.with_signed++;
    }
    totals.tested++;
  }
  return totals;
}
console.log(JSON.stringify(verifyFragmentIndex(translatedFragmentScreen)));
