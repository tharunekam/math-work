// Classify every six-label support, with no condition on its complement.
function replay() {
  function check(v,msg){if(!v)throw Error(msg);}
  function pop(x){let n=0;for(;x;x&=x-1)n++;return n;}
  const pairs=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push((1<<i)|(1<<j));
  const idx=new Map(pairs.map((p,i)=>[p,i]));
  const stars=Array.from({length:6},(_,i)=>pairs.reduce((s,p,j)=>p&(1<<i)?s|1<<j:s,0));
  const triangles=[], double=[], match=[];
  function edgeMask(labels){return pairs.reduce((s,p,j)=>(p&labels)===p?s|1<<j:s,0);}
  for(let labels=0;labels<64;labels++)if(pop(labels)===3){
    triangles.push(edgeMask(labels));if(labels&1)double.push(edgeMask(labels)|edgeMask(63^labels));
  }
  for(let a=0;a<15;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)
    if((pairs[a]|pairs[b]|pairs[c])===63)match.push((1<<a)|(1<<b)|(1<<c));
  check(match.length===15&&double.length===10,'matchings');const atoms=[...match,...double];
  const all=1<<15;
  // Every intersecting edge family is contained in a star or triangle.
  const colored=new Uint8Array(all), kinds=stars.concat(triangles);
  for(let i=0;i<kinds.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const mask=kinds[i]|kinds[j]|kinds[k];
    for(let sub=mask;;sub=(sub-1)&mask){colored[sub]=1;if(!sub)break;}
  }
  const reps=[7071,7100,7101],orbit=new Uint16Array(all),iso=Object.fromEntries(reps.map(k=>[k,0]));
  function permute(perm,unused){
    if(unused){for(let j=0;j<6;j++)if(unused>>j&1)permute(perm.concat(j),unused^(1<<j));return;}
    const pm=pairs.map(p=>{let s=0;for(let j=0;j<6;j++)if(p>>j&1)s|=1<<perm[j];return idx.get(s);});
    for(const r of reps){let image=0;for(let j=0;j<15;j++)if(r>>j&1)image|=1<<pm[j];
      check(!orbit[image]||orbit[image]===r,'distinct orbits');
      if(!orbit[image])iso[r]++;orbit[image]=r;}
  }
  permute([],63);
  const survives=new Uint8Array(all);survives[0]=1;let positive=0,color=0;
  const cases=Object.fromEntries(reps.map(k=>[k,0]));
  for(let s=1;s<all;s++){
    if(2*match.filter(m=>(s&m)===m).length>pop(s))continue;
    let ok=true;for(let t=s;t;t&=t-1)if(!survives[s^(t&-t)]){ok=false;break;}
    if(!ok)continue;survives[s]=1;
    if(atoms.filter(m=>(s&m)===m).reduce((u,m)=>u|m,0)!==s)continue;
    positive++;if(colored[s]){color++;continue;}
    check(orbit[s]!==0,'all non-three-colorable supports classified');cases[orbit[s]]++;
  }
  check(positive===4477&&color===3985,'global counts');
  for(const r of reps)check(iso[r]===cases[r],'complete orbit');
  const maskByName=(a,b)=>1<<idx.get((1<<a)|(1<<b));
  const e01=maskByName(0,1),e25=maskByName(2,5),e34=maskByName(3,4),e03=maskByName(0,3);
  for(const r of [7071,7101]){
    const last=r===7071?maskByName(0,2):maskByName(1,2);
    const list=atoms.filter(m=>(m&r)===m);const target=match.filter(m=>(m&r)===m&&(m&e01));
    check(target.length===1&&target[0]===(e01|e25|e34),'private triangle');
    for(const m of list){
      const h=k=>Number(Boolean(m&k));
      check(h(e25)===h(e01)+h(e03)&&h(e34)===h(e01)+h(last),'private-row margins on all extremals');
    }
  }
  const allowed=pairs.map((p,i)=>7100>>i&1?p:0).filter(Boolean);
  const non=pairs.filter(p=>!allowed.includes(p));
  const order=[0];while(order.length<6){
    const v=order[order.length-1];
    const next=[0,1,2,3,4,5].find(j=>!order.includes(j)&&non.includes((1<<v)|(1<<j)));
    check(next!==undefined,'cycle traversal');order.push(next);
  }
  check(non.includes((1<<order[0])|(1<<order[5])),'cycle closure');
  for(let i=0;i<3;i++)check(allowed.includes((1<<order[i])|(1<<order[i+3])),'three positive opposites');
  // Coefficient separation: t_j=10^(-1050-4j), j=0,...,9.
  const p10=n=>10n**BigInt(n);
  check(19n<p10(1100-1090),'old imbalance below all discarded scales');
  check(15n*6n*11n<10000n,'strict integrated row tolerance at retained types');
  check(18n*6n<p10(1100-1086),'every retained positive pair genuinely occupied');
  check(20n*11n<p10(1054-1050),'private smallest type below 1e-350');
  check(11n+6n*p10(1054-350)<p10(1054-348),'final TV below 1e-348');
  check(1n+2n*p10(1100-348)<p10(1100-132),'three-color tolerance');
  check(3n*(2n+p10(1100-348))<2n*p10(1100-320),'prism tolerance');
  return {status:'verified',six_label_pair_type_universe:all,ordinary_matching_extremals:match.length,
    double_triangle_extremals:double.length,positive_balanced_supports_passing_all_subset_inequalities:positive,
    properly_three_colorable:color,remaining_labeled_orbits:cases,prism_complement_cyclic_order:order,
    private_spokes_verified_on_all_extremals:[7071,7101],input_minimum_degree_shortfall:'<=1e-1100',
    final_comparison_total_variation:'<1e-348'};
}
console.log(JSON.stringify(replay(),null,2));
