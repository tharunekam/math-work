'use strict';
function pop(n){n-=n>>>1&0x55555555;n=(n&0x33333333)+(n>>>2&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function clean(n,w){for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))return false;return true;}
function legal(n){const groups=Array.from({length:n+1},()=>[]);for(let w=0;w<2**n;w++)if(clean(n,w))groups[pop(w)].push(w);return groups;}
function reverse32(x){
  x=((x&0x55555555)<<1)|((x>>>1)&0x55555555);x=((x&0x33333333)<<2)|((x>>>2)&0x33333333);
  x=((x&0x0f0f0f0f)<<4)|((x>>>4)&0x0f0f0f0f);x=((x&0x00ff00ff)<<8)|((x>>>8)&0x00ff00ff);
  return ((x<<16)|(x>>>16))>>>0;
}
// The per-word graph records pairs that cannot both occur in the opposite parity.
// Protect the remaining internal even-step progressions as each new site is chosen.
function independentClassifier(){
  const half=[legal(23),legal(22)];
  if(half[0].slice(15).some(x=>x.length)||half[1].slice(14).some(x=>x.length))throw Error('parity ceiling');
  for(const side of half)for(const group of side)group.sort((a,b)=>reverse32(a)-reverse32(b));
  const aps=[[],[]],cross=[];
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    const pair=[0,0];for(let j=0;j<4;j++){const p=a+j*d;pair[p%2]|=1<<(p>>1);}
    if(d%2)cross.push(pair);else aps[a%2].push(pair[a%2]);
  }
  return function classify(a,b,part,parts,emit){
    let nodes=0,leaves=0;
    const f=half[0][a].length<=half[1][b].length?0:1,v=1-f,n=23-v,k=f?a:b,side=f?b:a;
    const quad=Array.from({length:n},()=>[]);
    for(const ap of aps[v])for(let z=ap;z;z&=z-1){const bit=z&-z;quad[31-Math.clz32(bit)].push(ap^bit);}
    const fixed=half[f][side],first=Math.floor(part*fixed.length/parts),stop=Math.floor((part+1)*fixed.length/parts);
    for(let ordinal=first;ordinal<stop;ordinal++){
      const w=fixed[ordinal],graph=new Int32Array(n);
      for(const pair of cross){
        if((pair[f]&w)!==pair[f])continue;
        const p=pair[v],lo=p&-p,hi=p^lo;graph[31-Math.clz32(lo)]|=hi;graph[31-Math.clz32(hi)]|=lo;
      }
      function go(need,avail,used,g){
        nodes++;if(pop(avail)<need)return;
        if(!need){
          const h=[0,0];h[f]=w;h[v]=used;let val=0;
          for(let i=0;i<45;i++)if(h[i%2]>>(i>>1)&1)val+=2**i;emit(val);leaves++;return;
        }
        // Each color class is a clique of forbidden pairs, so it contributes at most one site.
        let possible=avail,color=0;const vs=[],cs=[];
        while(possible){
          color++;let cl=possible;
          while(cl){const bit=cl&-cl,i=31-Math.clz32(bit);possible^=bit;cl=(cl^bit)&g[i];vs.push(i);cs.push(color);}
        }
        for(let j=vs.length-1;j>=0&&cs[j]>=need;j--){
          const i=vs[j],bit=1<<i;avail^=bit;let next=avail&~g[i];if(pop(next)<need-1)continue;
          const gg=g.slice();for(const triple of quad[i]){
            const same=used&triple,sz=pop(same),rem=triple^same;
            if(sz===2)next&=~rem;else if(sz===1&&(next&rem)===rem){
              const lo=rem&-rem,hi=rem^lo;gg[31-Math.clz32(lo)]|=hi;gg[31-Math.clz32(hi)]|=lo;
            }
          }
          if(pop(next)>=need-1)go(need-1,next,used|bit,gg);
        }
      }
      go(k,2**n-1,0,graph);
    }
    return {nodes,leaves,first,stop};
  };
}
module.exports={independentClassifier};
