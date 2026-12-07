# Which large row can realize the 27/16 crossing?

Assume the unequal three-mark pair and that A signature 1 is marked, as in UNEQUAL_COMMON_PREDECESSOR.md. That proof supplies 0<w<6/11 at A signature 4, d->w for every unmarked B vertex d, and a compulsory unmarked A row v other than w with U_v>27/16.

For such v choose the largest b in {x,y} pointing to it. This choice exists since w is the unique A vertex sending to both. If wb>1/4, then every outgoing unmarked B neighbour d of v yields the returning path d->w->b->v. The local outgoing inequality of RETURN_PATH_PRICE.md charges at least min(w,b)=w per unit of d mass, so the total unmarked B mass sent to by v is at most g_v/w<1/(4w)<b. Therefore U_v is strictly less than its outgoing marked B mass plus b, at most x+y+c<=x+1<=8/5 since marked signature 1 sends to both y and c. This contradicts 27/16< U_v.

Consequently wb<=1/4. Since b>=x>6/11, w<11/24 and A<35/24. If v receives from y, then w<11/40, A<51/40 and (A-1)(B-1)>1/2 forces B>31/11. If w>=11/40, the only possible v receives from x and sends to y, so it has signature 1 or 5. Signature 1 is marked. Thus signature 5 must occur unmarked and must carry every row above the 27/16 cutoff in that range.
