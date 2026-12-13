function experiment(){
  const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b;
  const gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a<0n?-a:a};
  const product=xs=>xs.reduce(mul,[1n,0n]);
  const prime=x=>{if(x<2)return false;for(let d=2;d*d<=x;d++)if(x%d===0)return false;return true};
  const pool=(start,k)=>{let out=[];for(let p=start;out.length<k;p++)if(p%4===1&&prime(p))out.push(p);return out};
  const gaussian=p=>{for(let b=1;b*b<p;b++){let a=Math.round(Math.sqrt(p-b*b));if(a*a+b*b===p)return[BigInt(a),BigInt(b)]}throw Error("not split")};
  const mod=(x,p)=>((x%p)+p)%p;
  const inv=(x,p)=>{let y=1n;while(mod(x*y,p)!==1n)y++;return y};
  const assert=(b,s)=>{if(!b)throw Error(s)};
  const inc=(m,k)=>m.set(k,(m.get(k)||0)+1);
  const dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
  function histogram(points,p,g){
    let root=mod(-g[0]*inv(g[1],p),p), x=new Map(),y=new Map(),xy=new Map();
    for(let [a,b] of points){let u=mod(a+root*b,p),v=mod(a-root*b,p);inc(x,u);inc(y,v);inc(xy,u*p+v)}
    return {x,y,xy,max:Math.max(...xy.values()),line:x.get(0n)||0};
  }
  const cross=(a,b)=>Array.from(a).reduce((s,[k,v])=>s+v*(b.get(k)||0),0);
  const result=[];
  for(const [s,k,large,d] of [[10,2,1000,1],[12,3,10000,1],[16,4,100000,2],[20,5,1000000,2]]){
    const ps=pool(17,k).concat(pool(large,k)), gs=ps.map(gaussian), G=product(gs), P=norm(G), n=2*s*s;
    const grid=[[],[]];
    for(let x=-s;x<s;x++)for(let y=-s;y<s;y++)grid[(x+y+2*s)%2].push([BigInt(x),BigInt(y)]);
    const control=new Set();
    for(const a of grid[0])for(const b of grid[1])control.add(norm(sub(a,b)));
    for(const mode of ["single","paired"]){
      const tags=mode==="single"?ps.map((_,i)=>[i]):Array.from({length:k},(_,i)=>[i,i+k]);
      const total=tags.length*d, tagAt=new Map();
      for(let j=0;j<total;j++)tagAt.set(Math.floor((j+1)*n/(total+1)),tags[Math.floor(j/d)]);
      assert(tagAt.size===total,"unique defect indices");
      const shifts=tags.map(tag=>product(gs.filter((_,i)=>!tag.includes(i))));
      const coords=grid.map(C=>C.map((u,j)=>{let a=mul(G,u);return tagAt.has(j)?add(a,shifts[tags.indexOf(tagAt.get(j))]):a}));
      assert(new Set(coords.flat().map(z=>z.join(","))).size===2*n,"disjoint unique");
      const R2=coords.flat().reduce((r,z)=>norm(z)>r?norm(z):r,0n);
      const H=coords.map(C=>ps.map((p,i)=>histogram(C,BigInt(p),gs[i])));
      const bad=ps.map(()=>0), palette=new Set(), replay=new Set();
      const Ns=coords.map(C=>C.map(norm));let content=0n, checks=0, outlierPins=0;
      for(let i=0;i<n;i++){
        for(let j=0;j<n;j++){
          const L=norm(sub(coords[0][i],coords[1][j]));
          const L2=Ns[0][i]+Ns[1][j]-2n*dot(coords[0][i],coords[1][j]);
          assert(L===L2&&L>0n,"actual edge equality");
          palette.add(L);replay.add(L2);if(content!==1n)content=gcd(content,L);
          for(let h=0;h<ps.length;h++){if(L%BigInt(ps[h])!==0n)bad[h]++;checks++}
        }
      }
      assert(palette.size===replay.size&&Array.from(palette).every(x=>replay.has(x)),"palette equality");
      const local=ps.map((p,i)=>{
        const a=H[0][i],b=H[1][i],expected=n*n-cross(a.x,b.x)-cross(a.y,b.y)+cross(a.xy,b.xy);
        assert(bad[i]===expected,"incidence formula");
        assert(a.line===n-d&&b.line===n-d,"common line");
        const diffuse=4*Math.max(a.max,b.max)<=n, small=64*bad[i]<=n*n;
        if(diffuse&&small)assert((n-a.line)*n<=2*bad[i]&&(n-b.line)*n<=2*bad[i],"stability");
        return {p,maxAtomA:a.max,maxAtomB:b.max,badEdges:bad[i],commonLineA:a.line,commonLineB:b.line,diffuse,small};
      });
      const maxp=ps[ps.length-1], chosen=Array.from(tagAt).find(([j,t])=>t.includes(ps.length-1))[0];
      const outlier=[];
      for(let c=0;c<2;c++){
        const D=new Set();for(let j=0;j<n;j++)if(!tagAt.has(j))D.add(norm(sub(coords[c][chosen],coords[1-c][j])));
        outlier.push(D.size);outlierPins++;
      }
      const threshold=4n*R2<P*BigInt(maxp);
      if(threshold)assert(outlier.every(x=>x===n-total),"outlier injectivity");
      const unionBoundNumerator=n*n-2*bad.reduce((a,b)=>a+b,0);
      assert((n-total)*n>=unionBoundNumerator,"core extraction");
      result.push({s,n,k,d,mode,ps,P:P.toString(),G:G.map(String),R2:R2.toString(),primitiveContent:content.toString(),rawSubperiod:R2<P*P,threshold,core:n-total,control:control.size,actualPalette:palette.size,completeEdges:n*n,primeChecks:checks,local,outlierPinnedPalettes:outlier,outlierPins,unionBoundNumerator});
    }
  }
  return result;
}
console.log(JSON.stringify(experiment(),null,2));
