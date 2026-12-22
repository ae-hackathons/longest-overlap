# The Overlap Trap — How Greedy Can More Than Double the Length

We used AI and Lean to study how far the Greedy algorithm can fall short of the shortest common superstring. We constructed 180 eight-letter strings for which Greedy can use either 187 or 375 letters, depending on how it breaks ties. We proved that these are the shortest and longest possible runs on that input.

Our construction gives a lower bound of 25/12 for eight-letter inputs. We proved that this ratio is exact for a broader class of inputs. We also characterized which consecutive overlaps can coexist in a shortest string and proved a bound that relates Greedy’s output to repetition within each word.

The unrestricted ratio remains open. Any counterexample must contain a connected group of words that fails our new tests. A local Lean kernel replay checked 797 theorem declarations across 123 modules with zero errors.

Replay both runs and try all 24 orders of four words in the interactive demo.

## Project links

- [Math Hackathon entry](https://www.agencyhackathon.com/h/math-hackathon/p/cmxwhu36w0057p6326tercxmg)
- [Live presentation and demo](https://ae-hackathons.github.io/longest-overlap/)
- [Repository](https://github.com/ae-hackathons/longest-overlap)
- [Paper](https://ae-hackathons.github.io/longest-overlap/paper.pdf)
- [Public slides](https://ae-hackathons.github.io/longest-overlap/talk.pdf)
- [Google Slides for ae.studio](https://docs.google.com/presentation/d/1HBZKQ39qh2l8LhxpPY6xAWuZrWXPzqIxpRau0SEffYE/edit?usp=drivesdk)
- [Paper for ae.studio](https://drive.google.com/file/d/1bN7a_IUi1F2gvfE0IOCww6l0Cu1g9EmG/view?usp=drivesdk)
- [Try all 24 orders](https://ae-hackathons.github.io/longest-overlap/#order)
- [Shared loops demo](https://ae-hackathons.github.io/longest-overlap/#shared)
- [Proof guide](https://github.com/ae-hackathons/longest-overlap/blob/main/ORDER.md)
- [Length-eight theorems](https://github.com/ae-hackathons/longest-overlap/blob/main/LengthEight.lean)
- [Exact result on the restricted class](https://github.com/ae-hackathons/longest-overlap/blob/main/LengthEight/ConnectedOrder.lean)
- [Lean source](https://github.com/ae-hackathons/longest-overlap/blob/main/Overlap.lean)
- [Verification package](https://ae-hackathons.github.io/longest-overlap/lean-proof.zip)
- [Standalone proof](https://ae-hackathons.github.io/longest-overlap/length-eight-proof.zip)
- [Verification log](https://ae-hackathons.github.io/longest-overlap/verification-eight.txt)
- [Cover image](https://ae-hackathons.github.io/longest-overlap/banner.png)

Category is Other. The live presentation contains the public links and a step-by-step replay.
