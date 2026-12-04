const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const absolute=a=>a<0n?-a:a;
function sq(n){if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);while(true){let y=(x+n/x)/2n;if(y>=x)return x*x===n?x:null;x=y}}
function frac(n,d=1n){if(!d)throw Error('zero rational denominator');if(d<0n){n=-n;d=-d}const g=gcd(n,d);return[n/g,d/g]}
const add=(x,y)=>frac(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),sub=(x,y)=>frac(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const mul=(x,y)=>frac(x[0]*y[0],x[1]*y[1]),div=(x,y)=>frac(x[0]*y[1],x[1]*y[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const neg=P=>P?[P[0],[-P[1][0],P[1][1]]]:null;
const froot=x=>{let a=sq(x[0]),b=sq(x[1]);return a===null||b===null?null:[a,b]};
function search(H0,idx,R){
  const H=BigInt(H0),D=H*H-1n,rev=new Map([[0,1n],[1,H+1n],[-1,H-1n]]);
  for(let j=2;j<=Math.max(...idx.map(Math.abs));j++){rev.set(j,2n*H*rev.get(j-1)-rev.get(j-2));rev.set(-j,2n*H*rev.get(1-j)-rev.get(2-j))}
  const raw=idx.map(j=>(rev.get(j)**2n-1n)/4n);let g=gcd(gcd(raw[0],raw[1]),raw[2]);let [a,b,c]=raw.map(x=>x/g).sort((x,y)=>x<y?-1:1);
  const C=a*b*c,B=frac(a*b+b*c+c*a),L=frac(C*(a+b+c)),e=[-a*b,-a*c,-b*c];
  const curve=x=>(1n+a*x)*(1n+b*x)*(1n+c*x);
  function plus(P,Q){
    if(!P)return Q;if(!Q)return P;
    const [x,y]=P,[u,v]=Q;let m;
    if(eq(x,u)){if(!add(y,v)[0])return null;m=div(add(add(mul([3n,1n],mul(x,x)),mul(mul([2n,1n],B),x)),L),mul([2n,1n],y))}
    else m=div(sub(v,y),sub(u,x));
    const X=sub(sub(sub(mul(m,m),B),x),u);return[X,sub(mul(m,sub(x,X)),y)];
  }
  const point=x=>{const y=sq(curve(x));if(y===null)throw Error('bad square');return[frac(C*x),frac(C*y)]};
  const O=point(0n),P=point(4n*g),Q=point(4n*D*g),T=e.map(t=>[frac(t),frac(0n)]);
  function halfBest(A){
    let best=null,score=Infinity;
    for(const base of[plus(A,O),plus(A,neg(O))]){
      if(!base)return null;
      let [x,y]=base;const rs=e.map(t=>froot(sub(x,frac(t))));
      if(rs.some(r=>!r))throw Error('failed square-class halving');
      for(let mask=0;mask<8;mask++){let z=rs.map(([v,w],i)=>[mask&(1<<i)?-v:v,w]);
        if(!eq(mul(z[0],mul(z[1],z[2])),[-y[0],y[1]]))continue;
        const E=add(add(mul(z[0],z[1]),mul(z[1],z[2])),mul(z[2],z[0]));
        const h=[add(x,E),sub([-y[0],y[1]],mul(add(add(z[0],z[1]),z[2]),E))];
        const check=plus(h,h);if(!check||!eq(check[0],x)||!eq(check[1],y))throw Error('bad half');
        const scaled=div(h[0],frac(C)),sz=Math.max(absolute(scaled[0]).toString(2).length,scaled[1].toString(2).length);
        if(sz<score){score=sz;best=h;}
      }
    }
    return best;
  }
  const U=halfBest(P),V=halfBest(Q);if(!U||!V)throw Error('missing halves');
  const gens=[O,U,V],powers=gens.map(A=>{let q=[null];for(let i=1;i<=R;i++)q.push(plus(q[i-1],A));return q});
  const pwr=(i,k)=>k<0?neg(powers[i][-k]):powers[i][k];
  let found=new Set([String(4n*g),String(4n*D*g)]),swept=0;
  for(let i=0;i<=R;i++)for(let j=-R+i;j<=R-i;j++)for(let k=-R+i+Math.abs(j);k<=R-i-Math.abs(j);k++){
    if(!i&&(j<0||(!j&&k<=0)))continue;swept++;let A=plus(plus(pwr(0,i),pwr(1,j)),pwr(2,k));
    for(let Z of[null,...T]){
      let N=plus(A,Z);if(!N)continue;let x=div(N[0],frac(C));if(x[0]>0n&&x[1]===1n){if(sq(curve(x[0]))===null)throw Error('bad claimed point');found.add(String(x[0]))}
    }
  }
  return {H:H0,idx,coefficients:[a,b,c].map(String),g:String(g),swept,inputs:[...found].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};
}

const counts={},rows=[],I=[-4,-3,-2,-1,1,2,3,4];
for(const H of [4,6,8,10,12,14,20])for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++){
 const r=search(H,[I[i],I[j],I[k]],4);const n=r.inputs.length;counts[n]=(counts[n]||0)+1;
 if(n>2)rows.push(r);
}
console.log(JSON.stringify({counts,rows}));
