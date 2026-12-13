"use strict";
function audit(){
  const out={graphs:0,irregular:0,edge_walk_checks:0,diagonal_parity_checks:0,exception_neighborhood_checks:0,transport_checks:0,strict_transport_checks:0,strict_nonempty_leave_checks:0,clean_high_saturation_checks:0,actual_rank_two_controls:0,actual_rank_two_entry_checks:0,synthetic_anchor_controls:0,synthetic_anchor_entries:0,rounding_checks:0,integer_trace_checks:0};
  const ok=(x,msg)=>{if(!x)throw Error(msg)};
  const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const graphAudit=(rows)=>{
    const n=rows.length,mask=(1<<n)-1,g=rows.map(pop),L=Array(n).fill(0);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const c=pop(rows[i]&rows[j]);if(c>1)return;
      if(!c){L[i]|=1<<j;L[j]|=1<<i}
    }
    out.graphs++;if(new Set(g).size>1)out.irregular++;
    const A2=(i,j)=>pop(rows[i]&rows[j]);
    const AL=(i,j)=>pop(rows[i]&L[j]);
    const A3=(i,j)=>{let a=0;for(let k=0;k<n;k++)if(rows[i]>>k&1)a+=A2(k,j);return a};
    for(let i=0;i<n;i++){
      const q=pop(rows[i]&~L[i]);ok(q%2===0 && q===A3(i,i),"triangle matching parity");out.diagonal_parity_checks++;
      for(let j=0;j<n;j++){
        ok(A3(i,j)===g[i]+(rows[i]>>j&1)*(g[j]-1)-AL(i,j),"cubic entry identity");
        if(rows[i]>>j&1){ok(AL(i,j)===0&&A3(i,j)===g[i]+g[j]-1,"edge ledger");out.edge_walk_checks++}
      }
    }
    const Es=[0];for(let i=0;i<n;i++){Es.push(1<<i);for(let j=i+1;j<n;j++)Es.push((1<<i)|(1<<j))}
    for(const E of Es){
      let bad=E;for(let i=0;i<n;i++)if(E>>i&1)bad|=rows[i];
      const clean=mask&~bad,k=pop(E);
      for(let w=0;w<n;w++)if(!(E>>w&1)){
        ok(pop(rows[w]&bad)<=2*k,"bad neighbor injection");out.exception_neighborhood_checks++;
      }
      for(let v=0;v<n;v++)if(clean>>v&1){
        let ordinaryZero=true;for(let u=0;u<n;u++)if(u!==v&&(clean>>u&1)&&!((rows[v]|L[v])>>u&1)&&AL(u,v)!==0){ordinaryZero=false;break}
        if(!ordinaryZero)continue;
        let allIn=true;
        for(let w=0;w<n;w++)if(L[v]>>w&1){
          ok((rows[w]&clean&~(1<<v)&~L[v])===0,"leave transport");
          out.transport_checks++;
          if(!(E>>w&1)){ok(pop(L[v])+2*k+1>=g[w],"leave support inequality");allIn=false}
        }
        const min=Math.min(...g);
        if(pop(L[v])+2*k+1<min){
          ok(allIn,"strict support");out.strict_transport_checks++;
          if(L[v])out.strict_nonempty_leave_checks++;
          ok((rows[v]&L[v])===0,"triangle saturation");out.clean_high_saturation_checks++;
        }
      }
    }
  };
  for(let n=2;n<=6;n++){
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let m=0;m<2**pairs.length;m++){
      const rows=Array(n).fill(0);for(let p=0;p<pairs.length;p++)if(m>>p&1){const [i,j]=pairs[p];rows[i]|=1<<j;rows[j]|=1<<i}
      graphAudit(rows)
    }
  }
  // A genuine polarity graph over F_3 (13 vertices) exercises larger leave rows.
  const pts=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++)pts.push([1,i,j]);for(let i=0;i<3;i++)pts.push([0,1,i]);pts.push([0,0,1]);
  const rows=pts.map((v,i)=>pts.reduce((m,w,j)=>i!==j&&((v[0]*w[2]+v[2]*w[0]-2*v[1]*w[1])%3+3)%3===0?m|(1<<j):m,0));graphAudit(rows);
  // Genuine paths with a degree-two rational principal conjugate sector.
  const matmul=(A,B)=>A.map((r)=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
  for(const [n,a,b,c] of [[4,1,-1,0],[4,-1,-1,0],[5,0,-1,0],[3,0,0,0]]){
    const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Math.abs(i-j)===1?1:0));
    const A2=matmul(A,A),A3=matmul(A2,A),F=A3.map((r,i)=>r.map((x,j)=>x+a*A2[i][j]+b*A[i][j]+(i===j?c:0)));
    let anchor=null;for(let i=0;i<n&&!anchor;i++)for(let j=i+1;j<n;j++){const det=F[i][i]*F[j][j]-F[i][j]*F[i][j];if(det){anchor=[i,j,det];break}}
    ok(anchor,"nonzero rank two anchor");const [l,h,det]=anchor;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      ok(det*F[i][j]===F[h][h]*F[i][l]*F[l][j]-F[l][h]*(F[i][l]*F[h][j]+F[i][h]*F[l][j])+F[l][l]*F[i][h]*F[h][j],"rank two reconstruction");out.actual_rank_two_entry_checks++
    }
    out.actual_rank_two_controls++
  }
  for(let K=-4;K<=12;K++)for(let a=-3;a<=4;a++)for(let b=-3;b<=4;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
    const y=[1,1,a,b],z=[0,1,c,d],F=y.map((v,i)=>y.map((w,j)=>K*v*w+v*z[j]+z[i]*w));
    ok(F[0][0]*F[1][1]-F[0][1]**2===-1,"unimodular anchor");
    const Y=F.map(r=>r[1]-r[0]),Z=F.map((r,i)=>r[0]-K*Y[i]);
    for(let i=0;i<4;i++)for(let j=0;j<4;j++){ok(F[i][j]===K*Y[i]*Y[j]+Y[i]*Z[j]+Z[i]*Y[j],"unimodular reconstruction");out.synthetic_anchor_entries++}
    out.synthetic_anchor_controls++
  }
  for(let y=-100;y<=100;y++)for(let c=2;c<=6;c++){ok(4*Math.abs(y-1)<=(4*y-c)**2,"integral rounding");out.rounding_checks++}
  for(let d=2;d<=100000;d++){ok((d+1)**2%d===1,"trace divisibility");out.integer_trace_checks++}
  return out
}
const one=audit(),two=audit();if(JSON.stringify(one)!==JSON.stringify(two))throw Error("nondeterministic");console.log(JSON.stringify({...one,repeat_byte_identical:true,passed:true},null,2));
