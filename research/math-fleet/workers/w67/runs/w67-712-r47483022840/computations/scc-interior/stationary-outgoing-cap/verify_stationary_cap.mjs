function certifyCap(numerator,denominator,sideCost,shards=8) {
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
  const plus=a=>[max(0n,a[0]),max(0n,a[1])],c=I(numerator,denominator),one=I(1),zero=I(0);
  const top=scale(2,c)[1],stats={kappa:numerator+"/"+denominator,sideCost,boxes:0,capacity:0,priced:0,maxDepth:0,prices:{}};
  const numeratorList=[12,14,16,10,18,8,20,6,22,13,15,17,11,19,9,21,7,23,24,4,26,28];
  for(let shard=0;shard<shards;shard++){
    const endpoint=i=>unit+floor((top-unit)*BigInt(i),BigInt(shards));
    const q0=[[endpoint(shard),endpoint(shard+1)],[0n,unit/2n],sideCost?[unit/3n,2n*unit/3n]:[0n,unit]];
    const todo=[[q0,0]];
    while(todo.length){
      const [q,depth]=todo.pop();stats.boxes++;stats.maxDepth=Math.max(stats.maxDepth,depth);
      const [A,Z,s]=q,x=mul(Z,s),y=mul(Z,sub(one,s)),hA=div(one,A),A1=sub(A,one),ec=sub(c,one);
      if(A[0]>=c[1]&&sub(sub(c,div(sq(sub(A,c)),c)),Z)[1]<0n){stats.capacity++;continue;}
      const d=[mul(sq(x),hA)[0],x[1]],dTerm=mul(sub(scale(3,c),scale(2,A)),d);
      const u0=A[0]>=c[1]?plus(add(add(mul(A,sub(A,add(c,one))),Z),mul(ec,y))):zero;
      let ok=false;
      for(const k of numeratorList){
        const h=I(k,16),h8=scale(8,h),t=mul(h8,hA),r=sub(t,scale(2,mul(A,ec))),e=sub(scale(3,c),t);
        const base=sub(sub(sub(sub(h8,scale(4,sq(h))),scale(2,mul(c,Z))),mul(t,x)),mul(mul(t,A1),y));
        const quadratic=sub(add(mul(r,x),scale(2,sq(plus(add(sub(u0,x),mul(r,I(1,4))))))),mul(sq(r),I(1,8)));
        const u=r[0]>=0n?max(quadratic[0],mul(r,u0)[0]):quadratic[0];
        const low=base[0]+dTerm[0]+mul([min(0n,e[0]),min(0n,e[1])],y)[0]+u;
        if(low>0n){stats.priced++;stats.prices[k]=(stats.prices[k]||0)+1;ok=true;break;}
      }
      if(ok)continue;
      const sizes=q.map((v,i)=>(v[1]-v[0])*[10n,40n,27n][i]);
      const j=sizes.indexOf(sizes.reduce(max)),mid=floor(q[j][0]+q[j][1],2n);
      if(mid===q[j][0]||depth>=54)throw Error("unresolved box at depth "+depth);
      for(const h of [[q[j][0],mid],[mid,q[j][1]]]){const child=q.slice();child[j]=h;todo.push([child,depth+1]);}
    }
  }
  if(stats.boxes!==2*(stats.capacity+stats.priced)-shards)throw Error("partition count");
  return stats;
}

const result={unrestricted:certifyCap(5,3,false,8),sideCost:certifyCap(27,16,true,12)};
console.log(JSON.stringify(result,null,2));
