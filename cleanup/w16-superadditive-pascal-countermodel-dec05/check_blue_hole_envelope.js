function replay(){
  const out={graphs:0,parameterCases:0,extensionCases:0,incidenceEqualities:0,uniformBounds:0,greedySteps:0,greedyBounds:0,arbitraryPoolCases:0,failures:0};
  function check(x){if(!x){out.failures++;throw new Error(JSON.stringify(out));}}
  function choose(n,k){if(k<0||n<k||n<0)return 0;let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
  for(let n=2;n<=6;n++){
    const full=(1<<n)-1,pop=Array.from({length:full+1},(_,a)=>{let c=0;for(;a;a&=a-1)c++;return c;});
    const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    for(let mask=0;mask<(1<<edges.length);mask++){
      out.graphs++;
      const blue=Array(n).fill(0);for(let e=0;e<edges.length;e++)if(mask&(1<<e)){const [i,j]=edges[e];blue[i]|=1<<j;blue[j]|=1<<i;}
      const D=Math.max(...blue.map(b=>n-1-pop[b]));
      const U=Array(full+1).fill(full);
      for(let q=1;q<=full;q++){const b=q&-q;U[q]=U[q^b]&blue[31-Math.clz32(b)];}
      const M=Array(n+1).fill(0);for(let q=0;q<=full;q++)M[pop[q]]=Math.max(M[pop[q]],pop[U[q]]);
      for(let p=1;p<=n;p++){
        out.parameterCases++;
        const C=M[p];
        for(let q=0;q<=full;q++){
          const k=pop[q];if(k>p)continue;const r=p-k,K=n-k;
          const h=pop[U[q]],X=full^q;
          let total=0;
          for(let w=0;w<n;w++)if(U[q]&(1<<w))total+=choose(pop[blue[w]&X],r);
          check(total<=C*choose(K,r));out.extensionCases++;
          check(h*choose(K-1-D,r)<=total);out.uniformBounds++;
          if(n<=5){
            for(let x=X;;x=(x-1)&X){
              if(pop[x]>=r){let row=0,col=0;for(let w=0;w<n;w++)if(U[q]&(1<<w))row+=choose(pop[blue[w]&x],r);
                for(let y=x;;y=(y-1)&x){if(pop[y]===r)col+=pop[U[q|y]];if(y===0)break;}
                check(row===col);out.incidenceEqualities++;check(row<=C*choose(pop[x],r));out.arbitraryPoolCases++;
              }if(x===0)break;
            }
          }
        }
        let q=0;
        for(let k=0;k<p;k++){
          const h=pop[U[q]],K=n-k;let best=-1,chosen=0;
          for(let v=0;v<n;v++)if(!(q&(1<<v))){const h2=pop[U[q|(1<<v)]];if(h2>best){best=h2;chosen=1<<v;}}
          check(K*best>=Math.max(0,K-1-D)*h);out.greedySteps++;
          q|=chosen;
          const a=Math.max(0,n-p-D),b=n-p+1;
          check(Math.pow(b,k+1)*pop[U[q]]>=Math.pow(a,k+1)*n);out.greedyBounds++;
        }
      }
    }
  }return out;
}
console.log(JSON.stringify(replay(),null,2));
