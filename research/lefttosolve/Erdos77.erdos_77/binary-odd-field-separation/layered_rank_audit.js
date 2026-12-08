function auditLayeredRamsey(){
  function test(c,why){if(!c)throw Error(why);}
  function bit(x){let p=0;while(x){p^=1;x&=x-1;}return p;}
  function rank(A,p){
    if(!A.length)return 0;
    const a=A.map(row=>row.map(v=>(v%p+p)%p));let d=0;
    for(let j=0;j<a[0].length&&d<a.length;j++){
      let i=d;while(i<a.length&&!a[i][j])i++;if(i===a.length)continue;
      [a[i],a[d]]=[a[d],a[i]];
      const t=a[d][j];for(let r=d+1;r<a.length;r++){const q=a[r][j];if(q)for(let c=j;c<a[r].length;c++)a[r][c]=(a[r][c]*t-q*a[d][c]+p*p)%p;}
      d++;
    }return d;
  }
  function det(A){
    const a=A.map(row=>row.map(BigInt)),n=A.length;let prev=1n,sign=1n;
    if(!n)return 1n;
    for(let i=0;i<n-1;i++){
      let j=i;while(j<n&&!a[j][i])j++;if(j===n)return 0n;
      if(i!==j){[a[i],a[j]]=[a[j],a[i]];sign=-sign;}
      const pivot=a[i][i];for(let r=i+1;r<n;r++)for(let c=i+1;c<n;c++){const v=a[r][c]*pivot-a[r][i]*a[i][c];if(v%prev)throw Error('Bareiss');a[r][c]=v/prev;}prev=pivot;
    }
    return sign*a[n-1][n-1];
  }
  function connect(d){const t=2**d-1;return Array.from({length:t},(_,x)=>Array.from({length:t},(_,y)=>bit((x+1)&(y+1))));}
  let seed=360447;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  const result={gram_entries:0,binary_connector_ranks:0,odd_connector_ranks:0,exact_determinants:[],path_perturbations:0,shifted_cut_field_ranks:0,template_full_field_ranks:0,explicit_integer_path_minors:0,ramsey_graphs:0,ramsey_cases:[]};
  for(let d=2;d<=7;d++){
    const K=connect(d),t=K.length;
    for(let x=0;x<t;x++)for(let y=0;y<t;y++){
      let v=0;for(let z=0;z<t;z++)v+=K[x][z]*K[y][z];
      test(v===(x===y?2:1)*2**(d-2),'Gram');result.gram_entries++;
    }
    test(rank(K,2)===d,'binary connector');result.binary_connector_ranks++;
    for(const p of [3,5,7,11,13,17,31,127]){test(rank(K,p)===t,'odd connector');result.odd_connector_ranks++;}
    if(d<=6){const v=det(K), exp=((d-2)*t+d)/2;test((v<0n?-v:v)===(1n<<BigInt(exp)),'connector det');result.exact_determinants.push([d,t,v.toString(),exp]);}
  }
  for(let d=2;d<=4;d++)for(let b=2;b<=6;b++)for(let trial=0;trial<4;trial++){
    const K=connect(d),t=K.length,n=b*t;
    const template=Array.from({length:b},()=>Array(b).fill(0));
    for(let i=0;i<b;i++)for(let j=0;j<i-1;j++)template[i][j]=template[j][i]=rnd()>>>31;
    const band=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
      const a=Math.floor(i/t),f=Math.floor(j/t);
      if(a===f)return rnd()%13-6;
      return Math.abs(a-f)===1?K[i%t][j%t]:0;
    }));
    const tile=band.slice(t).map(row=>row.slice(0,n-t));
    const whole=band.map((row,i)=>row.map((v,j)=>v+template[Math.floor(i/t)][Math.floor(j/t)]));
    result.path_perturbations++;
    for(const p of [3,5,7,11,13]){
      test(rank(tile,p)===(b-1)*t,'arbitrary full blocks');result.shifted_cut_field_ranks++;
      test(rank(whole,p)>=(b-1)*t-rank(template,p),'template rank');result.template_full_field_ranks++;
    }
    if(d===2){test(det(tile)===det(K)**BigInt(b-1),'path determinant');result.explicit_integer_path_minors++;}
  }
  function monoMax(A,c){
    let best=0;
    function search(q,size){
      if(size+q.length<=best)return;
      if(size>best)best=size;
      while(q.length){
        if(size+q.length<=best)return;
        const v=q.pop();search(q.filter(w=>A[v][w]===c),size+1);
      }
    }
    search(Array.from({length:A.length},(_,i)=>i),0);return best;
  }
  for(let d=2;d<=3;d++)for(let b=2;b<=5;b++)for(let trial=0;trial<6;trial++){
    const K=connect(d),t=K.length,n=t*b,inside=Array.from({length:t},()=>Array(t).fill(0)),template=Array.from({length:b},()=>Array(b).fill(0));
    for(let i=0;i<t;i++)for(let j=0;j<i;j++)inside[i][j]=inside[j][i]=rnd()>>>31;
    for(let i=0;i<b;i++)for(let j=0;j<i-1;j++)template[i][j]=template[j][i]=rnd()>>>31;
    const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{const a=Math.floor(i/t),f=Math.floor(j/t);return a===f?inside[i%t][j%t]:Math.abs(a-f)===1?K[i%t][j%t]:template[a][f];}));
    for(const color of [0,1]){
      let maxBlocks=0;
      for(let mask=0;mask<2**b;mask++){
        const blocks=Array.from({length:b},(_,i)=>i).filter(i=>mask&(1<<i));
        if(blocks.every(i=>blocks.every(j=>Math.abs(i-j)<=1||template[i][j]===color)))maxBlocks=Math.max(maxBlocks,blocks.length);
      }
      test(monoMax(A,color)<=maxBlocks*monoMax(inside,color),'colored layer bound');
    }
    result.ramsey_graphs++;
    if(trial===0)result.ramsey_cases.push([b,t,monoMax(A,1),monoMax(A,0),rank(A,2),rank(A,3)]);
  }return result;
}
console.log(JSON.stringify(auditLayeredRamsey(),null,2));
