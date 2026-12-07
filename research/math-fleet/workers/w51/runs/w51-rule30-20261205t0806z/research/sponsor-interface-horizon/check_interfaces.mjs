function audit(maxBudget=8){
  const res=[];
  for(let budget=0;budget<=maxBudget;budget++){
    let work=[{row:1n,cost:0}],layers=[1],nodes=0;
    for(let h=1;h<=100;h++){
      const future=[];
      for(const {row,cost} of work){
        const oldWest=Number(row&1n),oldEast=Number((row>>BigInt(2*h-2))&1n);
        for(let east=0;east<=1;east++){
          const ec=cost+(east!==oldEast?1:0);
          if(ec>budget)continue;
          const tentative=(row<<1n)|(BigInt(east)<<BigInt(2*h));
          let tmp=tentative;
          for(let tick=0;tick<h;tick++)tmp=(tmp<<1n)^(tmp|(tmp>>1n));
          const west=(1-(h%2))^Number((tmp>>BigInt(h))&1n);
          const chosen=ec+(west!==oldWest?1:0);nodes++;
          if(chosen<=budget)future.push({row:tentative|BigInt(west),cost:chosen});
        }
      }
      layers.push(future.length);
      if(!future.length){
        const last=work[0];res.push({budget,first_empty:h,maximum_valid_horizon:h-1,last_example:last.row.toString(),last_example_cost:last.cost,layer_sizes:layers,branches_simulated:nodes});break;
      }
      if(future.length>180000)throw Error("implementation guard at "+budget+" "+h);
      work=future;
    }
  }
  return res;
}

function crossCheck(frontiers){
  return frontiers.map(r=>{
    const H=r.first_empty, offset=BigInt(H), width=2*H+1, mask=(1n<<BigInt(width))-1n;
    let nodes=0,maximumDeath=0;
    function death(row){
      for(let t=0;t<=H;t++){
        if(Number((row>>offset)&1n)!==1-(t%2))return t;
        row=((row<<1n)^(row|(row>>1n)))&mask;
      }
      throw Error("Outside candidate horizon");
    }
    function visit(start,used,row){
      const t=death(row); nodes++; maximumDeath=Math.max(maximumDeath,t);
      if(used===r.budget)return;
      for(let i=start;i<2*t;i++){
        const d=Math.floor(i/2)+1;
        const toggle=i%2===0 ? (1n<<BigInt(H-d+1))-1n : mask^((1n<<BigInt(H+d))-1n);
        visit(i+1,used+1,row^toggle);
      }
    }
    visit(0,0,mask);
    if(maximumDeath!==H)throw Error("Nonminimal horizon");
    // An independent linked witness must attain the complete preceding trace.
    const witness=BigInt(r.last_example), h=H-1;
    let population=0;
    for(let j=0;j<2*h;j++){
      population+=Number(((witness>>BigInt(j))^(witness>>BigInt(j+1)))&1n);
    }
    if(population!==r.last_example_cost || population>r.budget)throw Error("Wrong interface cost");
    let row=witness;
    for(let t=0;t<=h;t++){
      if(Number((row>>BigInt(h))&1n)!==1-(t%2))throw Error("Bad lower witness");
      row=(row<<1n)^(row|(row>>1n));
    }
    return {budget:r.budget,sharp_horizon:H,sparse_nodes:nodes,maximumDeath};
  });
}

function balance(nmax){let rings=0,sites=0;for(let n=1;n<=nmax;n++)for(let mask=0;mask<2**n;mask++){let y=0,e=0,g=0;for(let i=0;i<n;i++){const a=mask>>((i+n-1)%n)&1,b=mask>>i&1,c=mask>>((i+1)%n)&1;y+=a^(b|c);e+=a^b;g+=a&!b&c}if(2*y+4*g!==3*e)throw Error('balance');rings++;sites+=n}return {max_width:nmax,all_binary_rings:rings,site_checks:sites}}
const count = balance(14);
if (count.all_binary_rings !== 32766 || count.site_checks !== 425986) throw Error("Ring replay");
const frontiers=audit(13), independent=crossCheck(frontiers);
console.log(JSON.stringify(frontiers.map((row,i)=>({...row,independent_sparse:independent[i]})),null,2));
