function gcd(a,b) {
  if(a<0n)a=-a;
  if(b<0n)b=-b;
  while(b)[a,b]=[b,a%b];
  return a
}
function lcm(a,b) {
  const z=a/gcd(a,b)*b;
  return z<0n?-z:z
}
function root(n) {
  if(n<0n)throw Error('negative root');
  if(n<2n)return n;
  let x=1n<<BigInt((n.toString(2).length+1)>>1);
  for(;;) {
    let v=(x+n/x)>>1n;
    if(v>=x)return x;
    x=v
  }
}
function Q(n,d=1n) {
  if(n instanceof Fr)return n;
  return new Fr(BigInt(n),BigInt(d))
}
class Fr {
  constructor(n,d) {
    if(d===0n)throw Error('zero divisor');
    let g=gcd(n,d);
    if(d<0n)g=-g;
    this.n=n/g;
    this.d=d/g
  }
  add(v) {
    v=Q(v);
    return Q(this.n*v.d+v.n*this.d,this.d*v.d)
  }
  sub(v) {
    v=Q(v);
    return Q(this.n*v.d-v.n*this.d,this.d*v.d)
  }
  mul(v) {
    v=Q(v);
    return Q(this.n*v.n,this.d*v.d)
  }
  div(v) {
    v=Q(v);
    return Q(this.n*v.d,this.d*v.n)
  }
  sq() {
    return Q(this.n*this.n,this.d*this.d)
  }
  s() {
    return this.n+'/'+this.d
  }
  cmp(v) {
    v=Q(v);
    const c=this.n*v.d-v.n*this.d;
    return c<0n?-1:c>0n?1:0
  }
}
function Eadd(P,Q0,A,B) {
  if(!P)return Q0;
  if(!Q0)return P;
  let [x,y]=P,[X,Y]=Q0,s;
  if(!x.cmp(X)) {
    if(!y.add(Y).n)return null;
    s=x.sq().mul(3).add(A.mul(x).mul(2)).add(B).div(y.mul(2))
  }
  else s=Y.sub(y).div(X.sub(x));
  const z=s.sq().sub(A).sub(x).sub(X);
  return [z,s.mul(x.sub(z)).sub(y)]
}
function catalog(model,radius) {
  const [a,b,c]=model.slice(0,3).map(BigInt),scale=a*b*c,rs=[-a*b,-a*c,-b*c];
  const A=Q(-rs.reduce((s,v)=>s+v,0n)),B=Q(rs[0]*rs[1]+rs[0]*rs[2]+rs[1]*rs[2]);
  let seeds=[];
  for(const t of [0n,...model.slice(3).map(BigInt)]) {
    const v=(1n+a*t)*(1n+b*t)*(1n+c*t),w=root(v);
    if(w*w!==v)throw Error('source point');
    seeds.push([Q(scale*t),Q(scale*w)],[Q(scale*t),Q(-scale*w)])
  }
  let seen=new Map([['infinity',null]]),layer=[null];
  for(let i=0;i<radius;i++) {
    const list=[];
    for(let p of layer)for(let q of seeds) {
      const v=Eadd(p,q,A,B);
      if(!v)continue;
      let k=v[0].s()+','+v[1].s();
      if(!seen.has(k)) {
        seen.set(k,v);
        list.push(v)
      }
    }
    layer=list
  }
  let coord=new Map();
  for(let p of seen.values()) {
    if(!p)continue;
    for(let t of [null,...rs.map(r=>[Q(r),Q(0)])]) {
      let z=Eadd(p,t,A,B);
      if(z&&z[1].n) {
        let x=z[0].div(scale);
        coord.set(x.s(),x)
      }
    }
  }
  const height=v=>v.n<0n?(-v.n>v.d?-v.n:v.d):(v.n>v.d?v.n:v.d);
  return Array.from(coord.values()).sort((a,b)=>height(a)<height(b)?-1:height(a)>height(b)?1:a.cmp(b))
}
function rationalSquare(q) {
  if(q.n<0n)return false;
  let a=root(q.n);
  if(a*a!==q.n)return false;
  let b=root(q.d);
  return b*b===q.d
}
function sourceRatios(abc, inputs) {
  const rows = [Q(0), ...abc], ratios = new Map();
  for (const u of inputs) for (const A of rows) for (const B of rows) for (const C of rows) {
    if (A === B || A === C || B === C) continue;
    const bu = B.mul(u).add(1), cu = C.mul(u).add(1);
    if (!bu.n || !cu.n || !A.mul(u).add(1).n) continue;
    const r = B.sub(A).mul(cu).div(C.sub(A).mul(bu));
    if (r.cmp(0) > 0 && r.cmp(1) < 0) ratios.set(r.s(), r);
  }
  return Array.from(ratios.values());
}
function anchors(ratios, cap, maxGap) {
  const rows = new Map();
  for (const {n:h,d} of ratios) {
    for (let ia=1; ia<=cap; ia++) for (let ix=1; ix<=Math.floor(cap/ia); ix++) {
      const a=BigInt(ia), x=BigInt(ix), U=1n+a*x, den=(d-h)*x;
      let hi=(h*U-1n)/den;
      if (hi>BigInt(maxGap)) hi=BigInt(maxGap);
      if (!hi) continue;
      let lo=(h*U-U*hi*(U+x*hi)+den-1n)/den;
      if (lo<1n) lo=1n;
      for (let j=lo;j<=hi;j++) {
        const E=h*U-den*j, top=d*U*j;
        if (top%E) continue;
        const k=top/E;
        if (k<=j) continue;
        const scaled=h*E, y=root(scaled);
        if (y*y!==scaled) continue;
        const b=a+j,c=a+k,g=gcd(gcd(a,b),c), abc=[a,b,c].map(z=>z/g).join(',');
        const marks=rows.get(abc)||new Set(); marks.add(String(g*x)); rows.set(abc,marks);
      }
    }
  }
  return Array.from(rows, ([k,s])=>[k,Array.from(s)]);
}
function mergeCharts(records, target=new Map()) {
  for (const [k,xs] of records) {
    const values=target.get(k)||new Set();
    for (const x of xs) values.add(x);
    target.set(k,values);
  }
  return target;
}
function originalCharts(models,cap,gap,limit) {
  const out=new Map();
  for (const {abc, marks} of models) {
    const xs=catalog([...abc,...marks],2).slice(0,limit);
    const rs=sourceRatios(abc.map(a=>Q(a)),xs);
    mergeCharts(anchors(rs,cap,gap),out);
  }
  return Array.from(out,([k,v])=>[k,Array.from(v)]);
}
function sieveRecords(records,height) {
  const ms=[256,63,65,187,437,899],tables=ms.map(m=>new Set(Array.from({length:m},(_,i)=>(i*i)%m)));
  let out=[],checks=0;
  for(const [key,old] of records){
    const abc=key.split(',').map(BigInt);
    const allowed=ms.map((m,j)=>{
      const aa=abc.map(z=>Number(z%BigInt(m)));
      return Array.from({length:m},(_,k)=>tables[j].has(aa.reduce((v,a)=>v*(1+a*k)%m,1)));
    });
    const xs=new Set(old);
    for(let k=1;k<=height;k++){
      if(!ms.every((m,j)=>allowed[j][k%m]))continue;
      const x=BigInt(k),v=abc.reduce((v,a)=>v*(1n+a*x),1n),y=root(v);
      checks++;
      if(y*y===v)xs.add(String(x));
    }
    if(xs.size>=2)out.push([key,Array.from(xs).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)]);
  }
  return {checks,out};
}

module.exports={originalCharts,sieveRecords,sourceRatios,anchors};
