function checkCyclicPhases(){
  const mod=(x,p)=>((x%p)+p)%p;
  const pow=(x,n,p)=>{let z=1;for(let j=0;j<n;j++)z=(z*x)%p;return z;};
  const fac=n=>{let z=1;for(let j=2;j<=n;j++)z*=j;return z;};
  let mixed=0, affine=0, normalized=0, spectra=0, energies=0, coefficients=0, signals=0;
  function diff(A,hs,p,product){for(const v of hs){A=A.map((x,j)=>product?x*A[(j+v)%p]:mod(A[(j+v)%p]-x,p));}return A;}
  for(const [p,maxDegree] of [[5,3],[7,5]]){
    for(let m=0;m<=maxDegree;m++){
      const raw=Array.from({length:p},(_,x)=>pow(x,m,p));
      const high=Array.from({length:p},(_,x)=>pow(x,m+1,p));
      const f=fac(m+1)%p;
      const fInv=Array.from({length:p},(_,i)=>i).find(x=>x*f%p===1);
      for(let code=0;code<p**m;code++){
        let d=code,prod=1;const hs=[];
        for(let j=0;j<m;j++){hs.push(d%p);prod=prod*(d%p)%p;d=Math.floor(d/p);}
        const dm=diff(raw,hs,p,false),dh=diff(high,hs,p,false);
        for(let x=0;x<p;x++){
          if(dm[x]!==mod(prod*fac(m),p))throw Error("polarization");mixed++;
          if(dh[x]!==mod(dh[0]+x*prod*f,p))throw Error("affine phase");affine++;
          for(let a=0;a<p;a++){const scale=(a*fInv)%p;if(mod(scale*dh[x],p)!==mod(scale*dh[0]+a*prod*x,p))throw Error("normalized");normalized++;}
        }
        if(p!==5)continue;
        for(let fn=0;fn<3**p;fn++){
          let k=fn;const F=[];for(let j=0;j<p;j++){F.push(k%3-1);k=Math.floor(k/3);}
          const D=diff(F,hs,p,true);if(code===0 && m===0)signals++;
          for(let a=0;a<p;a++){
            const scale=(a*fInv)%p,c=mod(scale*dh[0],p);
            for(let nu=0;nu<p;nu++){
              const left=Array(p).fill(0),right=Array(p).fill(0);
              for(let x=0;x<p;x++){
                left[mod(-nu*x-scale*dh[x],p)]+=D[x];
                right[mod(-(nu+a*prod)*x,p)]+=D[x];
              }
              for(let j=0;j<p;j++){if(left[j]!==right[(j+c)%p])throw Error("Fourier coefficient in integer group ring");coefficients++;}
              spectra++;
              for(let z=0;z<p;z++){
                let l=0,r=0;for(let j=0;j<p;j++){l+=left[j]*left[(j+z)%p];r+=right[j]*right[(j+z)%p];}
                if(l!==r)throw Error("exact squared norm");
              }
              energies++;
            }
          }
        }
      }
    }
  }
  return {fields:[5,7],maximum_directions:[3,5],mixed_power_identities:mixed,
    affine_phase_identities:affine,normalized_phase_identities:normalized,
    full_ternary_signals_over_F5:signals,exact_Fourier_spectra:spectra,
    integer_group_ring_coefficients:coefficients,exact_Fourier_energies:energies};
}

console.log(JSON.stringify(checkCyclicPhases(),null,2));
