import {contactEquations} from './wide-contact.mjs';
import {recoverContactRectangle} from './exact_rectangles.mjs';

// For prescribed outer width H+gap, H is determined by the signs when
// rho=det-boundary[n] is nonzero. Multiplying each short-side equation
// by rho eliminates H without choosing any tentative parent size.
export function enumerateUnbalanced(poses,sourceSide,lo,hi,accept,pairLimit=2000000) {
  const n=poses.length,x=contactEquations(poses,sourceSide),d=x.det,B=x.boundary;
  const rho=d-B[n],r=rho<0n?-rho:rho;
  if(!rho)return {balanced:true,candidates:[0,0],examined:[0,0],integer:0,physical:0};
  if(n>44)throw Error('use a larger-counter implementation');
  const y=contactEquations(poses.map(([a,b,w,h])=>[b,a,h,w]),sourceSide);
  const m=2n*r*d,mod=(a,b)=>((a%b)+b)%b;
  // The first congruence gives an integral H. Each of the others is an
  // integer linear combination of all necessary per-rectangle congruences.
  const cols=B.slice(0,n).map(b=>[b,0n,0n]);
  const gaps=[-1n,1n],req=gaps.map(g=>[d*g,0n,0n]);
  let rand=20261206n;
  for(let i=0;i<n;i++){
    rand=(rand*1664525n+1013904223n)&0xffffffffn;
    const a=BigInt(i+1),b=rand|1n,row=x.short[i],v=row[n];
    for(let j=0;j<n;j++){
      const term=rho*row[j]+v*B[j];
      cols[j][1]+=a*term;cols[j][2]+=b*term;
    }
    for(let t=0;t<2;t++){
      const rhs=rho*d+v*d*gaps[t];req[t][1]+=a*rhs;req[t][2]+=b*rhs;
    }
  }
  for(const v of cols)for(let i=0;i<3;i++){for(const q of req)q[i]+=v[i];v[i]*=2n;}
  const key=(a,b,c)=>((mod(a,r)*m+mod(b,m))*m+mod(c,m)).toString();
  const split=Math.min(15,Math.floor(n/2));
  function walk(start,end,visit){
    let bits=0,a=0n,b=0n,c=0n;
    for(let j=0;j<2**(end-start);j++){
      if(j){const flip=j&-j,i=start+31-Math.clz32(flip);bits^=flip;const v=cols[i];
        if(bits&flip){a+=v[0];b+=v[1];c+=v[2];}else{a-=v[0];b-=v[1];c-=v[2];}}
      visit(bits,a,b,c);
    }
  }
  const first=new Map();walk(0,split,(m,a,b,c)=>{
    const k=key(a,b,c),previous=first.get(k);
    if(previous===undefined)first.set(k,m);else if(Array.isArray(previous))previous.push(m);else first.set(k,[previous,m]);
  });
  const candidates=[0,0],examined=[0,0];let integer=0,physical=0;
  function test(low,high,t){
    examined[t]++;
    const e=poses.map((_,i)=>((i<split?low/2**i:high/2**(i-split))&1)?1n:-1n);
    const rhs=e.reduce((a,v,j)=>a+v*B[j],-d*gaps[t]);
    if(rhs%rho)throw Error('integrality congruence failed');
    const h=rhs/rho,w=h+gaps[t],k=h<w?h:w;
    if(k<BigInt(lo)||k>BigInt(hi))return;
    const labels=[];
    for(const row of x.short){
      const q=e.reduce((a,v,j)=>a+v*row[j],h*row[n]-d);
      if(q<=0n||q% (2n*d)||q>200n*d)return;
      labels.push(Number(q/(2n*d)));
    }
    if(new Set(labels).size!==n||labels.reduce((a,v)=>a+v*(v+1),0)!==Number(h*w))return;
    integer++;
    const mask=labels.reduce((c,v)=>c|(1n<<BigInt(v-1)),0n).toString(16),tag=Number(k)+','+mask;
    if(accept.has(tag))return;
    const board=recoverContactRectangle(poses,sourceSide,Number(w),Number(h),labels,x,y);
    if(!board||board.some((p,j)=>BigInt(p[3]-p[4])!==e[j]))return;
    physical++;
    accept.add(tag,[Number(k),mask,Number(w),Number(h),e.reduce((m,v,j)=>m|(v===1n?1n<<BigInt(j):0n),0n).toString(16)],board);
  }
  walk(split,n,(high,a,b,c)=>{
    for(let t=0;t<2;t++){
      const rhs=req[t],rows=first.get(key(rhs[0]-a,rhs[1]-b,rhs[2]-c));
      if(rows===undefined)continue;
      if(Array.isArray(rows)){candidates[t]+=rows.length;for(const low of rows){if(examined[t]>=pairLimit)break;test(low,high,t);}}
      else{candidates[t]++;if(examined[t]<pairLimit)test(rows,high,t);}
    }
  });
  return {balanced:false,candidates,examined,integer,physical};
}
