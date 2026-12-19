# Working on FicroKanSharp

Add microKanren regression cases under `FicroKanSharp.Test`. Check the order and number of solutions when changing search behaviour.

Run these checks from the repository root.

```sh
nix develop -c dotnet build
nix develop -c dotnet test
```
