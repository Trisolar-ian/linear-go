# A three-move return in linear Go

On an empty path of six points, changing the repetition window by **one move** changes the outcome. Under simple ko with longer returns drawn, optimal play draws. With a three-ply ban and longer returns drawn, Black can force a win by opening on point 2.

![A three-move return on six sites](return.svg)

White is behind by one point after Black passes. White plays at 3. Black takes two stones at 1. White would like to take one at 2. The resulting diagram differs from the one just before Black's capture, but matches the diagram from three plies ago. This is a draw under the first convention and illegal under the second. Only the stones count for repetition. This illustration is a local example. The separate six-point certificate starts from the empty board.

## Rules and results

Play on a path, capture before testing suicide, no suicide, no komi. Two passes score the board as it stands. Stones and empty runs bordering only that colour count. Mixed runs and the empty board are neutral. Each action contributes a diagram to history. A pass never triggers a repeat. A placement matching one of the latest r diagrams, including the current one, is illegal under Kᵣ. Other repeats immediately draw.

* Under K₂, **every empty path of length at least five draws**. White protects a free endpoint next to a white string. If that string is captured, having two or more stones in it makes a one-stone recapture safe from simple ko. The proof handles an isolated stone in atari across a gap by tracking whether immediate recapture is banned. Five points with a central opening need separate treatment.
* Six points separate K₂ and K₃ from the empty board. A finite proof tree supplies each Black move and covers every legal White reply.
* The pictured example separates K₂ from every Kᵣ for r ≥ 3 with an arbitrarily long black string of length at least two. White has just played point 2 after a history with the first three points empty. Black can start the win by passing. This does not imply that Black can force this position.

## Validation

Run `lake build` and `lake env lean Audit.lean` from the root. See [Results.lean](../LinearGo/Results.lean) for statements. Force is an inductive strict-win certificate. Its player B is the player trying to force a win. The second part of draw swaps the colour roles after a pass on the empty board. The [finite clock](../LinearGo/Finite.lean) decreases on every nonterminal step. The six-point generator is optional and outside the trust boundary. Lean checks each branch, including the history and pass cases. The project uses Lean 4.36.0 and Std.

The asymptotic question for each fixed r ≥ 3 is open in this project. No result about full positional superko is claimed.
