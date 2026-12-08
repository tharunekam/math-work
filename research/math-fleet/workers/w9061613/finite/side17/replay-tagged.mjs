import { readFileSync } from 'node:fs';
const witness=JSON.parse(readFileSync(new URL('potential.json',import.meta.url),'utf8'));
function read(side,mask) {
  let q=witness.roots[side];
  for(let j=0;q>=6;j++) {
    if(j===16) throw Error('invalid decision depth');
    const [bit,lo,hi]=witness.nodes[q-6];
    q=(mask>>>bit)&1 ? hi : lo;
  }
  return q;
}
function verify(side,a,b,k) {
  const area=(a+2)*(b+2),point=(x,y)=>(b+2)*x+y,one=j=>1n<<BigInt(j);
  const hs=[...Array(2*a)].map((_,i)=>one(point(i%a,b+Math.floor(i/a))));
  const vs=[...Array(2*b)].map((_,i)=>one(point(a+Math.floor(i/b),i%b)));
  const extract=(bits,masks)=>masks.reduce((n,m,i)=>n+(bits&m?2**i:0),0);
  let core=0n;const tiles=[],points=[];
  for(let d=0;d<a+b-1;d++)for(let x=0;x<a;x++)if(x<=d&&d-x<b){points.push(point(x,d-x));core|=one(point(x,d-x));}
  for(let x=0;x<a;x++)for(let y=0;y<b;y++)for(let i=0;i<2;i++)for(let j=0;j<2;j++) {
    let m=0n;for(let z=0;z<3;z++)m|=one(point(x+2*i,y+z))|one(point(x+z,y+2*j));tiles.push(m);
  }
  const opt=tiles.filter(m=>(m&core)===0n),moves=tiles.map(m=>opt.includes(m)?m|one(area+k+opt.indexOf(m)):m);
  for(let x=0;x<=a;x++)for(let y=0;y<=b;y++)for(let j=0;j<k;j++)moves.push(one(point(x,y))|one(area+j));
  for(let j=0;j<opt.length;j++)moves.push(one(area+k+j));
  for(let j=0;j<k+opt.length;j++)points.push(area+j);
  const ways=points.map(p=>moves.filter(m=>!!(m&one(p)))),pbits=points.map(one);
  let nodes=0,ends=0,depth=0,edges=0;
  function walk(mask,level) {
    nodes++;depth=Math.max(depth,level);
    if(level>=45)throw Error('fuel exhaustion');
    let best=-1,count=100000,examined=0;
    for(let p=0;p<points.length;p++)if(!(mask&pbits[p])) {
      let possible=0;
      for(const m of ways[p])if(!(m&mask)&&++possible===count)break;
      if(possible<=1){best=p;break;}
      if(possible<count){best=p;count=possible;}
      if(++examined===4)break;
    }
    if(best<0) {
      ends++;
      const h=extract(mask,hs),v=extract(mask,vs),next=(side+1)%4,width=next<2?7:8;
      const base=2**width,out=side%2?v:h,com=base*base-1-out,dest=(com%base)*base+Math.floor(com/base);
      if(7+read(side,side%2?h:v)>3*k+read(next,dest))throw Error('false potential inequality');
      return;
    }
    for(const m of ways[best])if(!(m&mask)){edges++;walk(mask|m,level+1);}
  }
  walk(0n,0); return {side,a,b,k,nodes,edges,ends,depth};
}
const specs=[[0,7,7],[1,7,8],[2,8,8],[3,8,7]];
const rows=specs.flatMap(([side,a,b])=>[0,1,2,3].map(k=>verify(side,a,b,k)));
console.log(JSON.stringify({rows}));
