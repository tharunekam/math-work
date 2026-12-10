function audit(){
  const counts={graphs:0,irregular:0,polarityControls:0,partitions:0,nonemptyExactFanRows:0,codegreeChecks:0,positiveTightChecks:0,nonzeroResidualChecks:0,quantizationChecks:0,quantizationLocked:0,smallSlackControls:0,scalarGapChecks:0,vacancyDefectChecks:0,zeroRowChecks:0,lowRowChecks:0,crossedRowChecks:0,capacityChecks:0,largeFamilyChecks:0};
  function check(b,msg){if(!b)throw Error(msg)}
  function c4free(A){let n=A.length;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let c=0;for(let k=0;k<n;k++)c+=A[i][k]*A[j][k];if(c>1)return false}return true}
  function graph(A,full){if(!c4free(A))return;counts.graphs++;let n=A.length;let deg=A.map(r=>r.reduce((s,v)=>s+v,0));if(deg.some(d=>d!==deg[0]))counts.irregular++;
    let limit=full?3**n:Math.min(36,3**n);
    for(let code=0;code<limit;code++){
      let labels=[],x=full?code:((code*137+Math.floor(code/7)*17)%3**n);for(let i=0;i<n;i++){labels.push(x%3);x=Math.floor(x/3)}
      let S=[[],[]],outside=[];for(let i=0;i<n;i++){if(labels[i]<2)S[labels[i]].push(i);else outside.push(i)}if(!S[0].length||!S[1].length||!outside.length)continue;
      counts.partitions++;
      let d=A.map(row=>S.map(s=>s.reduce((a,i)=>a+row[i],0)));
      let J=new Set(outside.filter(i=>d[i][0]===1&&d[i][1]===1));if(J.size)counts.nonemptyExactFanRows+=J.size;
      for(let i=0;i<2;i++)for(let y of S[i]){let j=1-i,jdeg=0,other=0,fullsum=0;for(let x=0;x<n;x++)if(A[y][x]){fullsum+=d[x][j];if(J.has(x))jdeg++;else other+=d[x][j]}
        check(fullsum===jdeg+other&&other<=S[j].length-jdeg,"codegree residual");counts.codegreeChecks++;if(jdeg&&other)counts.nonzeroResidualChecks++;if(jdeg&&other===S[j].length-jdeg)counts.positiveTightChecks++;
      }
    }
  }
  for(let n=2;n<=6;n++){let edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);for(let m=0;m<2**edges.length;m++){let A=Array.from({length:n},()=>Array(n).fill(0));for(let k=0;k<edges.length;k++)if((m>>k)&1){let [i,j]=edges[k];A[i][j]=A[j][i]=1}graph(A,n<=5)}}
  for(let p of [2,3,5,7]){let pts=[];for(let x=0;x<p;x++)for(let y=0;y<p;y++)pts.push([1,x,y]);for(let x=0;x<p;x++)pts.push([0,1,x]);pts.push([0,0,1]);let A=pts.map((x,i)=>pts.map((y,j)=>+(i!==j&&x.reduce((s,v,k)=>s+v*y[k],0)%p===0)));check(c4free(A),"polarity");counts.polarityControls++; // selected disjoint target sets with genuine nonempty occupancy
    for(let w=0;w<A.length;w++){let nb=A[w].flatMap((v,i)=>v?[i]:[]);if(nb.length<2)continue;let S0=[nb[0]],S1=[nb[1]];let J=[w];for(let i=0;i<2;i++){let y=(i?S1:S0)[0],target=i?S0:S1;let js=A[y][w],other=A[y].reduce((s,v,x)=>s+(x!==w?v*target.reduce((a,z)=>a+A[x][z],0):0),0);check(other<=target.length-js,"polarity residual");counts.codegreeChecks++;if(js&&other===target.length-js)counts.positiveTightChecks++}}
  }
  for(let q=2;q<=100;q++)for(let K=0;K<q;K++)for(let a=-2;a<=3;a++)for(let e of [-K,0,K]){let x=a*q+e;counts.quantizationChecks++;if(0<=x&&x<q-K){check(a===0&&x<=K,"quantization");counts.quantizationLocked++}}
  for(let u=8;u<=300;u++){let r=(u-1)**2,D=u*(u-1)+1,t=2*D,b=t-u,s=1+t+t*b;check(s%2===1&&s<=t*t+1,"histogram");check(r>3*(2*u-1)&&r>4*u-3,"capacity");counts.capacityChecks+=2;let Q=t*(t+1)+t*u*u+(2*(s-1)-2*t*t-3*t)*u;check(Q===2*r*(r+1)+2,"gap two");check(t*(r+1)-u*(t-2)===2*r*r+2,"row ledger");counts.smallSlackControls++;
    for(let k=-3;k<=3;k++)for(let j=-3;j<=3;j++)for(let V=0;V<=6;V+=2){if(k+j!==0||k*k+j*j+V!==2)continue;check((k===0&&j===0&&V===2)||(Math.abs(k)===1&&j===-k&&V===0),"vacancy classification");counts.vacancyDefectChecks++}
    for(let n=0;n<=D+1;n++){let l1=r*(n-u+1)+1,l0=r+u-n-l1;if(l1>=0&&l0>=0)check(n===u-1&&l1===1&&l0===r,"zero vacancy");counts.zeroRowChecks++;
      l1=r*(n-u+1)+1-u+n;l0=r+u-1-n-l1;if(l1>=0&&l0>=0)check(n===u-1&&l1===0&&l0===r,"low vacancy");counts.lowRowChecks++;
      let hi=r*(n-u+1)+1+u+n,lo=r*(n-u+1)+1-u-n;check(!(hi>=0&&hi<=r+u+1-n&&lo>=0&&lo<=r+u-1-n),"crossed vacancy");counts.crossedRowChecks++;
    }
    for(let n=0;n<=10;n++){if((r+1)*n<=3*r+4*u+1)check(n<=3,"occupied cap");counts.capacityChecks++}
    let U=BigInt(u),T=BigInt(t),S=BigInt(s);let comparisons=u<=45?Array.from({length:t},(_,i)=>i+1):[1,2,u-2,u-1,u,u+1,u+2,t/2,t-1,t];
    for(let w of comparisons){let W=BigInt(w),Q=T*(T+1n)+T*W*W+(2n*(S-1n)-2n*T*T-3n*T)*W;let gap=2n*Q-(T-2n*W)*(T-2n*W+2n);check(gap===4n+4n*(U-1n)*(W-U)*(U*(W-U+1n)-2n)&&gap>=4n,"strict scalar separation");counts.scalarGapChecks++}
  }
  for(let i=0;i<1000;i++){let u=BigInt(8+i*101),t=2n*u*(u-1n)+2n,r=(u-1n)**2n,s=1n+t+t*(t-u);let Q=t*(t+1n)+t*u*u+(2n*(s-1n)-2n*t*t-3n*t)*u;check(Q===2n*r*(r+1n)+2n&&r>3n*(2n*u-1n)&&s%2n===1n,"large family");counts.largeFamilyChecks++}
  return {allPassed:true,counts,scope:"Actual C4-free labelled graph codegree/occupancy controls and polarity controls; exact integer ledger and scalar separation replays. No construction of large shifted witnesses or graph-level kernel proof."}
}
console.log(JSON.stringify(audit(),null,2));
