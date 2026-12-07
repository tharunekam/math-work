function verifyHistogramParity(){
  const n=5,pairs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  const states=3**pairs.length;
  let evenForkOrientations=0;
  for(let code=0;code<states;code++){
    let remaining=code;
    const outgoing=Array.from({length:n},()=>Array(n).fill(false)),degree=Array(n).fill(0);
    for(const [i,j]of pairs){
      const state=remaining%3;remaining=Math.floor(remaining/3);
      if(state===1){outgoing[i][j]=true;degree[i]++;}
      if(state===2){outgoing[j][i]=true;degree[j]++;}
    }
    const forks=Array(n).fill(0);
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
      if((outgoing[a][b]&&outgoing[a][c])||(outgoing[b][a]&&outgoing[b][c])||(outgoing[c][a]&&outgoing[c][b])){
        forks[a]++;forks[b]++;forks[c]++;
      }
    }
    if(forks.some(count=>count%2))continue;
    evenForkOrientations++;
    const histogram=Array(6).fill(0);for(const d of degree)histogram[d]++;
    if(histogram[3]>histogram[2]+4*histogram[4])throw Error("parity inequality failure");
  }
  let isolateAssignments=0;
  for(let code=0;code<3**9;code++){
    let remaining=code;const missing=[];
    for(let u=0;u<9;u++){missing.push(remaining%3);remaining=Math.floor(remaining/3);}
    if([0,1,2].some(v=>missing.filter(w=>w===v).length!==3))continue;
    isolateAssignments++;
    for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)
      if(missing.filter(v=>v!==i&&v!==j).length!==3)throw Error("isolate-pair fork count");
  }
  return {all_five_vertex_orientations:states,even_fork_orientations:evenForkOrientations,parity_inequality_passes:true,balanced_nine_vertex_isolate_assignments:isolateAssignments,all_three_isolated_pair_fork_counts:3};
}
console.log(JSON.stringify(verifyHistogramParity(),null,2));
