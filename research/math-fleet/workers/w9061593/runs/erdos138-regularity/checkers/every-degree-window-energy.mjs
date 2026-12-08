// Exact Gaussian-integer finite endpoint and Gowers comparisons.
function replay(){
 let instances=0,endpointBoxes=0,physicalCubes=0,sharp=0,strict=0,positive=0;
 for(const p of [2,3])for(let m=2;m<=(p===2?5:4);m++){
  const N=2**m,pow=(a,b)=>BigInt(a)**BigInt(b);
  const bit=Array.from({length:N},(_,u)=>u.toString(2).replaceAll('0','').length%2);
  function cube(f,a,h){let ph=0;for(let u=0;u<N;u++){let x=a;for(let i=0;i<m;i++)if((u>>i)&1)x+=h[i];
    let z=f[(x%p+p)%p];if(z===4)return [0,0];ph+=bit[u]?-z:z;}
    const q=(ph%4+4)%4;return [[1,0,-1,0][q],[0,1,0,-1][q]];}
  const tuples=(set,n,cb)=>{let t=[];function v(){if(t.length===n){cb(t);return;}for(const x of set){t.push(x);v();t.pop();}}v();};
  const group=Array.from({length:p},(_,i)=>i);
  for(let seed=0;seed<12;seed++){const f=group.map((x)=>seed===0?0:(x*x*(seed+1)+seed*x+seed)%5);
    let u=0,ui=0;tuples(group,m,h=>{for(let x=0;x<p;x++){let [r,i]=cube(f,x,h);u+=r;ui+=i;physicalCubes++;}});
    if(ui!==0||u<0)throw Error('Gowers positivity');
    for(let mask=1;mask<(1<<p);mask++){
     const A=group.filter(x=>(mask>>x)&1);let b=0,bi=0;
     tuples(A,2*m,e=>{let x=0;const h=[];for(let k=0;k<m;k++){x+=e[k];h.push(e[k+m]-e[k]);}
       const [r,i]=cube(f,x,h);b+=r;bi+=i;endpointBoxes++;});
     if(bi!==0||b<0)throw Error('diagonal endpoint positivity');
     const left=pow(b,N)*pow(p,m+1), right=BigInt(u)*pow(p,2*m*N);
     if(left>right)throw Error('constant-one cutoff removal');instances++;if(b>0)positive++;if(left===right)sharp++;else strict++;
    }
  }
 }return {instances,endpointBoxes,physicalCubes,sharp,strict,positive};
}
console.log(JSON.stringify(replay()));
