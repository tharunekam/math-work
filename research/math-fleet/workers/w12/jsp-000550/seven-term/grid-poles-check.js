function replay(){
  const ratios="6/5 5/4 4/3 3/2 5/3 2 12/5 5/2 3 10/3 15/4 4 5 6 20/3 15/2 10 12 15 20 30 60".split(" ");
  const p=1013, mod=x=>(x%p+p)%p, assert=(x,m)=>{if(!x)throw Error(m)};
  for(let i=2;i*i<=p;i++)assert(p%i!==0,"prime");
  const inv=Array(p).fill(0);inv[1]=1;for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i]);
  const mon=[],grid=[];
  for(let i=0;i<=7;i++)for(let j=0;j<7;j++)if(i+j<=7&&(i+j)%2===1&&i!==7)mon.push([i,j]);
  for(let i=-3;i<=3;i++)for(let j=-3;j<=3;j++)if(i>0||(i===0&&j>0))grid.push([i,j]);
  const zero=()=>Array(7).fill(0), add=(u,v)=>u.map((x,i)=>mod(x+v[i])), scale=(u,c)=>u.map(x=>mod(x*c));
  const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0));
  function gauss(input,n){
    const a=input.map(row=>row.map(mod));let piv=[],row=0;
    for(let c=0;c<n&&row<a.length;c++){
      let k=row;while(k<a.length&&!a[k][c])k++;if(k===a.length)continue;
      [a[k],a[row]]=[a[row],a[k]];const u=inv[a[row][c]];
      for(let j=c;j<n;j++)a[row][j]=mod(a[row][j]*u);
      for(let i=0;i<a.length;i++)if(i!==row&&a[i][c]){const v=a[i][c];for(let j=c;j<n;j++)a[i][j]=mod(a[i][j]-v*a[row][j]);}
      piv.push(c);row++;
    }
    return {a,piv};
  }
  function kernel(rows,n){
    const {a,piv}=gauss(rows,n),out=[];
    for(let j=0;j<n;j++)if(!piv.includes(j)){const v=Array(n).fill(0);v[j]=1;piv.forEach((c,i)=>v[c]=mod(-a[i][j]));out.push(v);}
    return out;
  }
  function* choose(n,k,start=0,pre=[]){
    if(k===0){yield pre;return}
    for(let j=start;j<=n-k;j++)yield* choose(n,k-1,j+1,[...pre,j]);
  }
  function rankSmall(rows){
    const a=rows.map(r=>r.slice());if(!a.length)return 0;
    let rank=0;
    for(let c=0;c<a[0].length&&rank<a.length;c++){
      let k=rank;while(k<a.length&&!a[k][c])k++;if(k===a.length)continue;
      [a[k],a[rank]]=[a[rank],a[k]];
      // cross-multiplication: do not normalize the pivot row.
      const u=a[rank][c];
      for(let i=rank+1;i<a.length;i++)if(a[i][c]){const v=a[i][c];for(let j=c;j<a[i].length;j++)a[i][j]=mod(u*a[i][j]-v*a[rank][j]);}
      rank++;
    }
    return rank;
  }
  const rowSupport=grid.map(([x,y],i)=>x===2&&Math.abs(y)!==2?i:-1).filter(i=>i>=0);
  const colSupport=grid.map(([x,y],i)=>Math.abs(y)===2&&Math.abs(x)!==2?i:-1).filter(i=>i>=0);
  const results=[];
  for(const ratio of ratios){
    const [num,den=1]=ratio.split("/").map(Number),r=mod(num*inv[den]);
    function aPow(e){const q=Math.floor(e/7),j=e-7*q;let v=1;for(let i=0;i<Math.abs(q);i++)v=mod(v*(q<0?inv[r]:r));const out=zero();out[j]=v;return out;}
    function mul(a,b){
      let out=zero();for(let i=0;i<7;i++)for(let j=0;j<7;j++){const k=i+j;out[k%7]=mod(out[k%7]+a[i]*b[j]*(k>=7?r:1));}return out;
    }
    const c1=add(scale(aPow(0),-2),scale(aPow(-2),2));
    const c2=add(add(scale(aPow(0),-5),scale(aPow(-2),4)),aPow(-4));
    const c3=add(add(scale(aPow(0),mod(-176*inv[7])),scale(aPow(-2),18)),add(scale(aPow(-4),6),scale(aPow(-6),mod(8*inv[7]))));
    const z=[aPow(1),mul(aPow(1),c1),mul(aPow(1),c2),mul(aPow(1),c3)];
    function seriesMul(a,b){let out=Array.from({length:4},zero);for(let i=0;i<4;i++)for(let j=0;i+j<4;j++)out[i+j]=add(out[i+j],mul(a[i],b[j]));return out}
    const zs=[[aPow(0),zero(),zero(),zero()]];for(let i=1;i<=7;i++)zs.push(seriesMul(zs[i-1],z));
    for(let h=0;h<4;h++){
      let v=zs[7][h];
      for(const [s,j,c] of [[1,5,-14],[2,3,49],[3,1,-36]])if(h>=s)v=add(v,scale(zs[j][h-s],c));
      v=add(v,scale(aPow(0),-r*[1,-14,49,-36][h]));assert(v.every(x=>x===0),"formal expansion");
    }
    const inverse=[1,14,147,1408],columns=[];
    for(const [i,j] of mon){
      // independent binomial expansion rather than the recurrence used in the Python check.
      const choose2=j*(j-1)/2, choose3=j*(j-1)*(j-2)/6;
      const zjp=[aPow(0),scale(c1,j),add(scale(c2,j),scale(mul(c1,c1),choose2)),add(add(scale(c3,j),scale(mul(c1,c2),j*(j-1))),scale(mul(mul(c1,c1),c1),choose3))].map(v=>mul(v,aPow(j)));
      assert(JSON.stringify(zjp)===JSON.stringify(zs[j]),"binomial expansion mismatch");
      const off=(7-i-j)/2,col=[];
      for(let h=1;h<4;h++){let v=zero();for(let b=0;b<=h-off;b++)v=add(v,scale(zjp[h-off-b],inverse[b]));col.push(...v);}
      columns.push(col);
    }
    const rows=Array.from({length:21},(_,i)=>columns.map(col=>col[i]));
    for(const h of [2,4,6,8]){
      const b=kernel(rows.slice(0,7*(h/2-1)),mon.length),d=b.length;
      if(h===8){assert(d===0,`nonzero high contact ${ratio}`);results.push({ratio,h,d,checked:0});continue;}
      const E=grid.map(([x,y])=>b.map(v=>dot(v,mon.map(([i,j])=>mod(x**i*y**j)))));
      assert(gauss(E,d).piv.length===d,`evaluation kernel ${ratio}`);
      let checked=0;
      if(h===6){
        let min=24;
        for(const ix of choose(24,d-1)){
          const v=kernel(ix.map(i=>E[i]),d);
          if(v.length!==1)continue;
          checked++;min=Math.min(min,E.filter(row=>dot(row,v[0])!==0).length);
        }
        assert(min>=8,`small support ${ratio}`);results.push({ratio,h,d,checked,min});continue;
      }
      const H=kernel(Array.from({length:d},(_,j)=>E.map(row=>row[j])),24);
      assert(H.length===24-d,"parity dimension");
      const hc=Array.from({length:24},(_,i)=>H.map(row=>row[i])), supports=[];
      const bound=h===2?2:5;
      for(const ix of choose(24,bound)){
        checked++;
        if(rankSmall(ix.map(i=>hc[i]))<bound){
          assert(h===4,`small h2 support ${ratio}`);
          const comp=E.filter((_,i)=>!ix.includes(i));
          assert(kernel(comp,d).length===1,`extra dimension ${ratio}`);
          supports.push(ix);
        }
      }
      if(h===4){
        const keys=supports.map(x=>x.join(",")).sort(),expected=[rowSupport.join(","),colSupport.join(",")].sort();
        assert(JSON.stringify(keys)===JSON.stringify(expected),`extra h4 supports ${ratio}`);
        // A support of size <=4 would yield at least 20 size-five supersets, impossible.
      }
      results.push({ratio,h,d,checked,supports});
    }
  }
  return {prime:p,mon,grid,results,total_tested:results.reduce((s,r)=>s+r.checked,0)};
}
console.log(JSON.stringify(replay(),null,2));
