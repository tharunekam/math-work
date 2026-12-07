function directCap(numerator,denominator,shards=4){
  const unit=49152n;
  function floor(n,d){const q=n/d;return n<0n && n%d!==0n?q-1n:q;}
  function ceil(n,d){return -floor(-n,d);}
  const min=(a,b)=>a<=b?a:b,max=(a,b)=>a>=b?a:b;
  const I=(n,d=1)=>[floor(BigInt(n)*unit,BigInt(d)),ceil(BigInt(n)*unit,BigInt(d))];
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
  function mul(a,b){const t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [floor(t.reduce(min),unit),ceil(t.reduce(max),unit)];}
  function sq(a){const l=a[0]*a[0],r=a[1]*a[1];return [a[0]<=0n&&a[1]>=0n?0n:floor(min(l,r),unit),ceil(max(l,r),unit)];}
  function div(a,b){if(b[0]<=0n)throw Error("nonpositive divisor");return mul(a,[floor(unit*unit,b[1]),ceil(unit*unit,b[0])]);}
  function scale(n,a){n=BigInt(n);return n>=0n?[n*a[0],n*a[1]]:[n*a[1],n*a[0]];}
  const plus=a=>[max(0n,a[0]),max(0n,a[1])];

  const c=I(numerator,denominator),one=I(1),zero=I(0),third=I(1,3),Amax=scale(2,c);
  const summary={kappa:numerator+"/"+denominator,boxes:0,pruned:0,priced:0,maxDepth:0,prices:{}};
  const prices=[12,14,10,16,8,18,6,20,11,13,15,17,9,19,7,21,22,24,26,28];
  const pieces=[
    {low:I(8,9)[0],high:unit,small:true},
    {low:unit,high:c[0],small:false},
    {low:c[0],high:Amax[1],small:false}
  ];
  let starts=0;
  for(const [piece,sp] of pieces.entries())for(let i=0;i<shards;i++){
    starts++;
    const end=j=>sp.low+floor((sp.high-sp.low)*BigInt(j),BigInt(shards));
    const q0=[[end(i),end(i+1)],[0n,unit],sp.small?zero:[0n,mul(Amax,c)[1]]],todo=[[q0,0]];
    while(todo.length){
      const [q,depth]=todo.pop(),[A,x,y]=q;summary.boxes++;summary.maxDepth=Math.max(summary.maxDepth,depth);
      if(summary.boxes>2500000)throw Error("too many boxes");
      const iA=div(one,A),cA=mul(c,A),z=add(x,y),d0=mul(sq(x),iA),den=sub(cA,z),A1=sub(A,one);
      if(d0[0]>third[1]||(!sp.small&&den[1]<0n)){summary.pruned++;continue;}
      let elo=0n;
      if(!sp.small&&den[1]>0n){
        const num=mul(plus(A1),sq(y));
        elo=max(elo,floor(num[0]*unit,den[1]));
      }else if(!sp.small&&den[1]===0n&&A1[0]>0n&&y[0]>0n){summary.pruned++;continue;}
      const highA=piece===2&&A[0]>=c[1];
      if(highA){
        if(sub(sub(c,div(sq(sub(A,c)),c)),z)[1]<0n){summary.pruned++;continue;}
        const dn=mul(c,sub(A,z)),nm=mul(plus(sub(A,c)),sq(y));
        if(dn[1]>0n)elo=max(elo,floor(nm[0]*unit,dn[1]));
        else if(nm[0]>0n){summary.pruned++;continue;}
      }
      const d=[d0[0],min(x[1],third[1]-elo)],e=[elo,sp.small?third[1]-d0[0]:min(y[1],third[1]-d0[0])];
      if(d[0]>d[1]||e[0]>e[1]){summary.pruned++;continue;}
      const D=mul(sub(scale(3,c),scale(2,A)),d),ec=sub(c,one);
      const u0=highA?plus(add(add(mul(A,sub(A,add(c,one))),z),mul(ec,y))):zero;
      let winner=false;
      for(const k of prices){
        const h=I(k,16),h8=scale(8,h),p=mul(h8,iA),r=sub(p,scale(2,mul(A,ec)));
        const base=sub(sub(sub(sub(h8,scale(4,sq(h))),c),mul(p,x)),sp.small?zero:mul(mul(p,A1),y));
        const quadratic=sub(add(mul(r,x),scale(2,sq(plus(add(sub(u0,x),mul(r,I(1,4))))))),mul(sq(r),I(1,8)));
        const U=r[0]>=0n?max(quadratic[0],mul(r,u0)[0]):quadratic[0];
        const low=base[0]+D[0]+mul(sub(scale(3,c),p),e)[0]+U;
        if(low>=0n){summary.priced++;summary.prices[k]=(summary.prices[k]||0)+1;winner=true;break;}
      }
      if(winner)continue;
      const names=q.map((v,j)=>(v[1]-v[0])*[10n,20n,12n][j]);const idx=names.indexOf(names.reduce(max)),mid=floor(q[idx][0]+q[idx][1],2n);
      if(mid===q[idx][0]||depth>=54)throw Error("unresolved "+q.map(i=>i.join(",")).join(";"));
      for(const half of [[q[idx][0],mid],[mid,q[idx][1]]]){const child=q.slice();child[idx]=half;todo.push([child,depth+1]);}
    }
  }
  if(summary.boxes!==2*(summary.pruned+summary.priced)-starts)throw Error("partition count");
  return summary;
}
const result={short:directCap(4,3,4),strong:directCap(25,18,4)};
console.log(JSON.stringify(result,null,2));
