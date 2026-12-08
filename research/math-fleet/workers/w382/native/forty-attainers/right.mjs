/** Enumerate right halves of a fixed size that extend the supplied physical left masks. */
const bits = Array.from({length:90}, (_,i) => 1n << BigInt(i));
const allSites = (1n << 90n)-1n;
const nearMask = (1n << 22n)-1n;
const farMask = (1n << 23n)-1n;

function forbidden(word) {
  let result = 0n;
  for (let d=1n; d<=29n; d++) {
    const up=word<<d, down=word>>d, up2=up<<d, down2=down>>d;
    result |= (up&up2&(up2<<d)) | (down&down2&(down2>>d)) |
              (up&down&down2) | (up&up2&down);
  }
  return result;
}

function evenBits(word) {
  let x = word & 0x55555555;
  x=(x|(x>>>1))&0x33333333;
  x=(x|(x>>>2))&0x0f0f0f0f;
  x=(x|(x>>>4))&0x00ff00ff;
  return (x|(x>>>8))&0xffff;
}

function auditWitness(word) {
  for (let d=1n; d<=29n; d++)
    if (word&(word>>d)&(word>>(2n*d))&(word>>(3n*d))) throw Error("Progression in witness "+word);
}

export function enumerateRight(words,capacity,goal,margins=[]) {
  const masks=[], hits=margins.map(()=>0);
  let nodes=0,leaves=0,rightBranches=0,nearBranches=0,rootClosed=0;
  let maxNodes=0,maxDepth=0,fibres=0,maxFibre=0;

  function insufficient(near,far) {
    if (capacity[near]+capacity[far]<goal) return true;
    if (capacity[near+(far%2)*4194304]+capacity[far>>>1]<goal) return true;
    const odd=evenBits(near)+2048*evenBits(far);
    const even=evenBits(near>>>1)+2048*evenBits(far>>>1);
    if (capacity[odd]+capacity[even]<goal) return true;
    const board=near+4194304*far;
    for (let i=0; i<margins.length; i++) {
      const lowSize=2**margins[i], rest=Math.floor(board/lowSize);
      const upper=capacity[board%lowSize]+capacity[rest%8388608]+capacity[Math.floor(rest/8388608)];
      if (upper<goal) { hits[i]++; return true; }
    }
    return false;
  }

  for (const left of words) {
    const prior=masks.length, firstNode=nodes, original=BigInt(left);
    function visit(on,board,reversed,even,odd,selected,depth) {
      nodes++;
      maxDepth=Math.max(maxDepth,depth);
      if (selected===goal) {
        auditWitness(on);
        masks.push(on.toString());
        return;
      }
      const near=Number((board>>45n)&nearMask), far=Number((board>>67n)&farMask);
      if (insufficient(near,far)) {
        leaves++; if (depth===0) rootClosed++;
        return;
      }
      let candidates=near&~Number((on>>45n)&nearMask), offset=45;
      if (candidates) nearBranches++;
      else {
        candidates=far&~Number((on>>67n)&farMask);
        if (!candidates) { leaves++; return; }
        offset=67; rightBranches++;
      }
      const low=candidates&-candidates, point=offset+31-Math.clz32(low), index=89-point;
      const parity=index%2 ? odd : even;
      const blocked=((reversed>>BigInt(index+1)) & (parity>>BigInt((index>>>1)+1))) << BigInt(point+1);
      visit(on,board&~bits[point],reversed,even,odd,selected,depth+1);
      const mark=bits[index>>>1];
      visit(on|bits[point],board&~blocked,reversed|bits[index],
        index%2 ? even : even|mark,index%2 ? odd|mark : odd,selected+1,depth+1);
    }
    let reversed=0n, even=0n, odd=0n;
    for (let point=0; point<45; point++) if (original&bits[point]) {
      const index=89-point;
      reversed|=bits[index];
      if (index%2) odd|=bits[index>>>1]; else even|=bits[index>>>1];
    }
    visit(original,allSites&~forbidden(original),reversed,even,odd,0,0);
    const partners=masks.length-prior;
    if (partners) fibres++;
    maxFibre=Math.max(maxFibre,partners);
    maxNodes=Math.max(maxNodes,nodes-firstNode);
  }
  if (new Set(masks).size!==masks.length) throw Error("Repeated witness within input range");
  return {words:words.length,nodes,leaves,nearBranches,rightBranches,maxNodes,maxDepth,
    rootClosed,fibres,maxFibre,hits,masks};
}
