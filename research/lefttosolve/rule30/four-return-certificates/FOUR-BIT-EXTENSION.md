# Four-bit extensions of the singleton return map

Each of the 662 admissible eight-tick boundary words acts on a block of four Rule 30 cells by a permutation. At bit $j$, that permutation XORs the original bit with a Boolean function of the $j$ lower input bits. The four functions use 1, 2, 4 and 8 bits of truth-table data, so there are 32,768 possible encoded maps.

An independent scalar cell recurrence enumerated the 662 boundary words. For each word it checked all 16 four-cell inputs and all 256 eight-cell inputs against the physical transfer table. The total was **180,064 input/output checks**, including the word emitted by each block. The same program compared the fast symbolic composition to direct function composition at every input for all 21,692,416 choices of incoming word and old map. All **347,078,656 truth-table entries** agreed.

This gives a finite verification of the update used to extend the previously computed 92-cell orbit to 96 cells and then to 100 cells. To check the spatial slices, a further forward simulation started with 384 different 100-cell rows. It compared the complete symbolic and direct states at 21 times through 4,096 updates and obtained 8,064 matches.

Run `node verify-nibble-composition.js` for the exhaustive operator check and `node period-map-100.js short` for the direct 100-cell forward simulation. The long-period orbit and its admissible first-wrap phase list require the actual return-map runs.
