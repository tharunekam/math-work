const mod=x=>(x%5+5)%5;
function signed(shape){return [shape,shape.map(x=>-x)];}
const shapes={V:[...signed([0,0,1]),...signed([0,1,3]),...signed([1,3,4])],T:[[-1,0,1]],R:signed([-2,-1,0,1]),A:[[-1,0,0,1]],S:[[0,1],[0,2]],P:[[0]]};
function cap(w,lo,hi){let best=0;
 for(const a of shapes[lo])for(const b of shapes[hi])for(let shift=0;shift<5;shift++){
  let z=0;for(const x of a)for(const y of b)z+=w[mod(shift+x-y)];best=Math.max(best,z);
 }return best;
}
const tests=[];
for(let code=1;code<243;code++){
 const w=Array.from({length:5},(_,i)=>Math.trunc(code/3**i)%3);
 if(!w.includes(1)||w[0]!==Math.max(...w)||w[1]>w[4]||w[1]===w[4]&&w[2]>w[3])continue;
 const b={};for(const a of Object.keys(shapes))for(const c of Object.keys(shapes))b[a+c]=cap(w,a,c);
 const demand=w.reduce((u,v)=>u+v,0)+w[0],peak=w[0];tests.push({w,b,demand,peak});
}

const b=tests.find(t=>t.w.join()==="2,0,1,1,0").b;for(const [key,value] of Object.entries({VT:8,VR:11,VA:11,VV:10,VS:7,VP:4,SS:6,SP:3,PP:2}))if(b[key]!==value)throw Error("angle capacity "+key);console.log(JSON.stringify(b));
