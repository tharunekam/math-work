import fs from 'node:fs';
const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url),'utf8'));
function checkCounts(p,m){const H=p*m,B=1<<H,all=1<<p;let g=0,basic=0,basisExtra=0,second=0;for(let s=0;s<B;s++){let pass=true;const hit=w=>{let x=s;for(let t=0;t<H;t++){let bit=(w>>>(t%p))&1,b=(w>>>((t+1)%p))&1;if(bit&&(x&1)===b)return true;x=(x>>>1)^(x|((x<<1)|bit));}return false;};for(let j=0;j<p&&pass;j++)pass=hit(1<<j);if(!pass)continue;basic++;let adjacent=0;for(let j=0;j<p;j++)if(!hit((1<<j)|(1<<((j+1)%p))))adjacent++;if(adjacent){basisExtra++;second+=adjacent;}for(let w=1;w<all&&pass;w++)pass=hit(w);if(pass)g++;}const x=2**m;return {p,m,x,g,basic,extra:basic-g,adjacentUnion:basisExtra,adjacentSum:second,quadraticApprox:x**p-p*x**(p-1)+(p*(p-1)/2-p)*x**(p-2)};}
function countFourBySurvivors(m){const p=4,H=4*m;if(H>32)throw Error('32-bit horizon');const relation=(x,b)=>(x>>>1)^(x|((x<<1)|b));const at=(s,w,t)=>{let x=s;for(let i=0;i<t;i++)x=relation(x,(w>>>(i&3))&1);return x&1;};const witnessed=(s,w)=>{let x=s;for(let i=0;i<H;i++){const b=(w>>>(i&3))&1;if(b&&(x&1)===((w>>>((i+1)&3))&1))return true;x=relation(x,b);}return false;};let survivors=new Map(),classes={};
  for(let w=1;w<16;w++){if(!(w&(w-1)))continue;let count=0;
    const visit=(t,seed)=>{if(t===H){if([1,2,4,8].every(v=>witnessed(seed,v))){count++;const mask=survivors.get(seed)||0;survivors.set(seed,mask|(1<<w));}return;}
      const bit=(w>>>(t&3))&1;
      if(!bit){visit(t+1,seed);visit(t+1,seed+(1<<t));}
      else {const target=1^((w>>>((t+1)&3))&1),needed=at(seed,w,t)^target;visit(t+1,seed+(needed<<t));}
    };visit(0,0);classes[w]=count;
  }
  const histogram={};for(let v of survivors.values())histogram[v]=(histogram[v]||0)+1;const x=2**m,base=(x-1)**4,g=base-survivors.size,approx=x**4-4*x**3+2*x**2;
  return {m,x,H,g,extra:survivors.size,second_order_remainder:g-approx,single_word_counts:classes,pattern_histogram:histogram};
}
const tests=checkCounts;
const direct=(function(uptoBits){const rows=[];for(let p=3;p<=9;p++)for(let m=1;p*m<=uptoBits;m++){let H=p*m,B=1<<H,counts=Array(p).fill(0);const hit=(x,code)=>{for(let t=0;t<H;t++){let b=(code>>>(t%p))&1,next=(code>>>((t+1)%p))&1;if(b&&(x&1)===next)return true;x=(x>>>1)^(x|((x<<1)|b));}return false;};for(let seed=0;seed<B;seed++){let pass=true;for(let j=0;j<p&&pass;j++)pass=hit(seed,1<<j);if(!pass)continue;for(let j=0;j<p;j++){let D=(1<<j)|(1<<((j+1)%p));if(!hit(seed,D))counts[j]++;}}const expected=(2**m-1)**(p-2);if(counts.some((x,r)=>x!==((m===1&&r+1===H)?0:expected)))throw Error(JSON.stringify({p,m,H,counts,expected}));rows.push({p,m,H,counts});}return rows;})(15),second=[];
for(const p of [3,4])for(let m=1;m<=Math.floor(18/p);m++)second.push(tests(p,m));
const extended=Array.from({length:7},(_,i)=>countFourBySurvivors(i+2));
for(const [path,got] of [['rotations.json',direct],['second-order.json',second],['period-four.json',extended]])if(JSON.stringify(read(path))!==JSON.stringify(got))throw Error(path);
console.log(JSON.stringify({physical:direct.length,secondOrder:second.length,periodFour:extended.map(r=>[r.m,r.g,r.extra])}));
